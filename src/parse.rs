//! Parser for the textual IR.
//!
//! ```text
//! # comments start with '#'
//! fn gcd(a, b) {
//! entry:
//!   br loop
//! loop:
//!   done = eq b, 0
//!   cbr done, exit, body
//! body:
//!   t = rem a, b
//!   a = copy b
//!   b = copy t
//!   br loop
//! exit:
//!   ret a
//! }
//! ```
//!
//! The first block is the entry block and may not be a branch target.
//! Phi instructions use the form `x = phi [label: value], [label: value]`.

use crate::ir::{BinOp, Block, BlockId, Function, Inst, Operand, Terminator, Var};
use std::collections::HashMap;
use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {
    pub line: usize,
    pub message: String,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "line {}: {}", self.line, self.message)
    }
}

impl std::error::Error for ParseError {}

fn err<T>(line: usize, message: impl Into<String>) -> Result<T, ParseError> {
    Err(ParseError {
        line,
        message: message.into(),
    })
}

#[derive(Debug, Clone, PartialEq)]
enum Tok {
    Ident(String),
    Int(i64),
    Sym(char),
}

impl fmt::Display for Tok {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Tok::Ident(s) => write!(f, "`{s}`"),
            Tok::Int(i) => write!(f, "`{i}`"),
            Tok::Sym(c) => write!(f, "`{c}`"),
        }
    }
}

fn lex(text: &str, line: usize) -> Result<Vec<Tok>, ParseError> {
    let chars: Vec<char> = text.chars().collect();
    let mut toks = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
        } else if c.is_ascii_alphabetic() || c == '_' {
            let start = i;
            while i < chars.len() && (chars[i].is_ascii_alphanumeric() || "_.".contains(chars[i])) {
                i += 1;
            }
            toks.push(Tok::Ident(chars[start..i].iter().collect()));
        } else if c.is_ascii_digit()
            || (c == '-' && i + 1 < chars.len() && chars[i + 1].is_ascii_digit())
        {
            let start = i;
            i += 1;
            while i < chars.len() && chars[i].is_ascii_digit() {
                i += 1;
            }
            let s: String = chars[start..i].iter().collect();
            match s.parse::<i64>() {
                Ok(v) => toks.push(Tok::Int(v)),
                Err(_) => return err(line, format!("integer `{s}` does not fit in 64 bits")),
            }
        } else if "(){}[],:=".contains(c) {
            toks.push(Tok::Sym(c));
            i += 1;
        } else {
            return err(line, format!("unexpected character `{c}`"));
        }
    }
    Ok(toks)
}

struct Cursor<'a> {
    line: usize,
    toks: &'a [Tok],
    pos: usize,
}

impl<'a> Cursor<'a> {
    fn new(line: usize, toks: &'a [Tok]) -> Self {
        Cursor { line, toks, pos: 0 }
    }

    fn peek(&self) -> Option<&'a Tok> {
        self.toks.get(self.pos)
    }

    fn next(&mut self) -> Option<&'a Tok> {
        let t = self.toks.get(self.pos);
        self.pos += 1;
        t
    }

    fn describe(t: Option<&Tok>) -> String {
        t.map_or("end of line".to_string(), |t| t.to_string())
    }

    fn sym(&mut self, c: char) -> Result<(), ParseError> {
        match self.next() {
            Some(Tok::Sym(s)) if *s == c => Ok(()),
            other => err(
                self.line,
                format!("expected `{c}`, found {}", Self::describe(other)),
            ),
        }
    }

    fn ident(&mut self, what: &str) -> Result<&'a str, ParseError> {
        match self.next() {
            Some(Tok::Ident(s)) => Ok(s),
            other => err(
                self.line,
                format!("expected {what}, found {}", Self::describe(other)),
            ),
        }
    }

    fn end(&self) -> Result<(), ParseError> {
        match self.peek() {
            None => Ok(()),
            Some(t) => err(self.line, format!("unexpected {t} at end of line")),
        }
    }
}

struct Parser {
    func: Function,
    var_ids: HashMap<String, Var>,
    labels: HashMap<String, BlockId>,
}

impl Parser {
    fn var(&mut self, name: &str) -> Var {
        if let Some(&v) = self.var_ids.get(name) {
            return v;
        }
        let v = self.func.add_var(name);
        self.var_ids.insert(name.to_string(), v);
        v
    }

    fn operand(&mut self, cur: &mut Cursor) -> Result<Operand, ParseError> {
        match cur.next() {
            Some(Tok::Int(i)) => Ok(Operand::Const(*i)),
            Some(Tok::Ident(name)) => Ok(Operand::Var(self.var(name))),
            other => err(
                cur.line,
                format!(
                    "expected a variable or an integer, found {}",
                    Cursor::describe(other)
                ),
            ),
        }
    }

    fn label(&self, cur: &mut Cursor) -> Result<BlockId, ParseError> {
        let name = cur.ident("a block label")?;
        match self.labels.get(name) {
            Some(&b) => Ok(b),
            None => err(cur.line, format!("unknown block `{name}`")),
        }
    }
}

/// Parse one function.
pub fn parse(src: &str) -> Result<Function, ParseError> {
    let mut lines = Vec::new();
    for (i, raw) in src.lines().enumerate() {
        let text = raw.split('#').next().unwrap_or("");
        let toks = lex(text, i + 1)?;
        if !toks.is_empty() {
            lines.push((i + 1, toks));
        }
    }
    let Some((first_line, header)) = lines.first() else {
        return err(1, "empty input: expected `fn name(params) {`");
    };

    // Header: fn name(a, b) {
    let mut cur = Cursor::new(*first_line, header);
    match cur.next() {
        Some(Tok::Ident(kw)) if kw == "fn" => {}
        other => {
            return err(
                *first_line,
                format!("expected `fn`, found {}", Cursor::describe(other)),
            )
        }
    }
    let name = cur.ident("a function name")?.to_string();
    let mut p = Parser {
        func: Function::new(name),
        var_ids: HashMap::new(),
        labels: HashMap::new(),
    };
    cur.sym('(')?;
    if cur.peek() != Some(&Tok::Sym(')')) {
        loop {
            let param = cur.ident("a parameter name")?;
            if p.var_ids.contains_key(param) {
                return err(cur.line, format!("duplicate parameter `{param}`"));
            }
            let v = p.var(param);
            p.func.params.push(v);
            match cur.next() {
                Some(Tok::Sym(',')) => continue,
                Some(Tok::Sym(')')) => break,
                other => {
                    return err(
                        cur.line,
                        format!("expected `,` or `)`, found {}", Cursor::describe(other)),
                    )
                }
            }
        }
    } else {
        cur.sym(')')?;
    }
    cur.sym('{')?;
    cur.end()?;

    // The closing brace must be the last line.
    let body_end = match lines.iter().position(|(_, t)| t == &[Tok::Sym('}')]) {
        Some(i) => i,
        None => return err(lines.last().map_or(1, |l| l.0), "missing closing `}`"),
    };
    if body_end + 1 != lines.len() {
        return err(lines[body_end + 1].0, "unexpected text after the function");
    }
    let body = &lines[1..body_end];

    // First pass: collect labels so that branches can refer forward.
    let is_label = |t: &[Tok]| matches!(t, [Tok::Ident(_), Tok::Sym(':')]);
    for (line, toks) in body {
        if is_label(toks) {
            let Tok::Ident(name) = &toks[0] else {
                unreachable!()
            };
            if p.labels.contains_key(name) {
                return err(*line, format!("duplicate block label `{name}`"));
            }
            let id = BlockId(p.labels.len());
            p.labels.insert(name.clone(), id);
        }
    }
    if p.labels.is_empty() {
        return err(*first_line, "a function needs at least one block");
    }

    // Second pass: build the blocks.
    let mut blocks: Vec<Block> = Vec::new();
    let mut block_lines: Vec<usize> = Vec::new();
    let mut open = false; // the last block has no terminator yet
    for (line, toks) in body {
        let line = *line;
        if is_label(toks) {
            if open {
                return err(line, "the previous block has no terminator");
            }
            let Tok::Ident(name) = &toks[0] else {
                unreachable!()
            };
            blocks.push(Block {
                name: name.clone(),
                insts: Vec::new(),
                term: Terminator::Ret(Operand::Const(0)),
            });
            block_lines.push(line);
            open = true;
            continue;
        }
        if blocks.is_empty() {
            return err(line, "instruction before the first block label");
        }
        if !open {
            return err(line, "instruction after the block's terminator");
        }
        let mut cur = Cursor::new(line, toks);
        let head = cur.ident("an instruction")?;
        let block = blocks.len() - 1;
        match head {
            "br" => {
                let target = p.label(&mut cur)?;
                cur.end()?;
                blocks[block].term = Terminator::Br(target);
                open = false;
            }
            "cbr" => {
                let cond = p.operand(&mut cur)?;
                cur.sym(',')?;
                let then_bb = p.label(&mut cur)?;
                cur.sym(',')?;
                let else_bb = p.label(&mut cur)?;
                cur.end()?;
                blocks[block].term = if then_bb == else_bb {
                    Terminator::Br(then_bb)
                } else {
                    Terminator::Cbr {
                        cond,
                        then_bb,
                        else_bb,
                    }
                };
                open = false;
            }
            "ret" => {
                let v = p.operand(&mut cur)?;
                cur.end()?;
                blocks[block].term = Terminator::Ret(v);
                open = false;
            }
            "print" => {
                let arg = p.operand(&mut cur)?;
                cur.end()?;
                blocks[block].insts.push(Inst::Print { arg });
            }
            _ => {
                let dst_name = head.to_string();
                cur.sym('=')?;
                let opname = cur.ident("an operation")?;
                let dst = p.var(&dst_name);
                let inst = match opname {
                    "copy" => Inst::Copy {
                        dst,
                        src: p.operand(&mut cur)?,
                    },
                    "phi" => {
                        let mut args = Vec::new();
                        loop {
                            cur.sym('[')?;
                            let pred = p.label(&mut cur)?;
                            cur.sym(':')?;
                            let value = p.operand(&mut cur)?;
                            cur.sym(']')?;
                            args.push((pred, value));
                            if cur.peek() == Some(&Tok::Sym(',')) {
                                cur.next();
                            } else {
                                break;
                            }
                        }
                        Inst::Phi { dst, args }
                    }
                    other => {
                        let Some(op) = BinOp::from_mnemonic(other) else {
                            return err(line, format!("unknown operation `{other}`"));
                        };
                        let lhs = p.operand(&mut cur)?;
                        cur.sym(',')?;
                        let rhs = p.operand(&mut cur)?;
                        Inst::Bin { dst, op, lhs, rhs }
                    }
                };
                cur.end()?;
                blocks[block].insts.push(inst);
            }
        }
    }
    if open {
        return err(lines[body_end].0, "the last block has no terminator");
    }
    p.func.blocks = blocks;

    // The entry block may not be the target of a branch.
    for (i, b) in p.func.blocks.iter().enumerate() {
        if b.term.successors().contains(&Function::ENTRY) {
            return err(
                block_lines[i],
                format!(
                    "block `{}` branches to the entry block `{}`; add a block in front of it",
                    p.func.blocks[i].name, p.func.blocks[0].name
                ),
            );
        }
    }
    Ok(p.func)
}

#[cfg(test)]
mod tests {
    use super::*;

    const GCD: &str = "
# Euclid
fn gcd(a, b) {
entry:
  br loop
loop:
  done = eq b, 0
  cbr done, exit, body
body:
  t = rem a, b
  a = copy b
  b = copy t
  br loop
exit:
  ret a
}
";

    #[test]
    fn parses_and_prints_round_trip() {
        let f = parse(GCD).unwrap();
        assert_eq!(f.name, "gcd");
        assert_eq!(f.blocks.len(), 4);
        assert_eq!(f.params.len(), 2);
        let printed = f.to_string();
        let again = parse(&printed).unwrap();
        assert_eq!(f, again);
    }

    #[test]
    fn parses_phis_and_negative_constants() {
        let src = "fn f(x) {\nentry:\n  cbr x, a, b\na:\n  br j\nb:\n  br j\nj:\n  y = phi [a: -9223372036854775808], [b: x]\n  ret y\n}\n";
        let f = parse(src).unwrap();
        let Inst::Phi { args, .. } = &f.blocks[3].insts[0] else {
            panic!("expected a phi")
        };
        assert_eq!(args[0], (BlockId(1), Operand::Const(i64::MIN)));
    }

    #[test]
    fn reports_errors_with_line_numbers() {
        let e = parse("fn f() {\nentry:\n  x = frob 1, 2\n  ret x\n}").unwrap_err();
        assert_eq!(e.line, 3);
        assert!(e.message.contains("frob"));

        let e = parse("fn f() {\nentry:\n  br nowhere\n}").unwrap_err();
        assert!(e.message.contains("nowhere"));

        let e = parse("fn f() {\nentry:\n  x = copy 1\n}").unwrap_err();
        assert!(e.message.contains("terminator"));

        let e = parse("fn f() {\nentry:\n  br entry\n}").unwrap_err();
        assert!(e.message.contains("entry block"));
    }

    #[test]
    fn identical_cbr_targets_become_br() {
        let f = parse("fn f(x) {\nentry:\n  cbr x, a, a\na:\n  ret 1\n}").unwrap();
        assert_eq!(f.blocks[0].term, Terminator::Br(BlockId(1)));
    }
}
