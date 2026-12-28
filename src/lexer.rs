use crate::ast::*;

#[derive(Debug, Clone, PartialEq)]
pub enum Tok {
    Int(i128),
    Float(f64),
    Str(Vec<StrPart>),
    Id(String),
    /// Keyword or punctuation.
    P(&'static str),
    Eof,
}
#[derive(Debug, Clone, PartialEq)]
pub enum StrPart { Lit(Vec<u8>), Code(String, u32) }

#[derive(Debug, Clone)]
pub struct Token { pub t: Tok, pub line: u32, pub nl: bool }

const KW: &[&str] = &[
    "fn", "let", "var", "if", "else", "while", "for", "in", "return", "break", "continue",
    "struct", "enum", "match", "true", "false", "mut", "own", "const", "as", "test", "par", "use",
];
// Longest first.
const PUNCT: &[&str] = &[
    "<<=", ">>=", "+%=", "-%=", "*%=",
    "+%", "-%", "*%", "->", "=>", "==", "!=", "<=", ">=", "&&", "||", "<<", ">>", "..",
    "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=",
    "+", "-", "*", "/", "%", "=", "<", ">", "!", "~", "&", "|", "^",
    "(", ")", "[", "]", "{", "}", ",", ":", ";", ".",
];

pub fn lex(src: &str, first_line: u32) -> Res<Vec<Token>> {
    let b = src.as_bytes();
    let mut i = 0;
    let mut line = first_line;
    let mut nl = true;
    let mut out = Vec::new();
    'outer: while i < b.len() {
        let c = b[i];
        if c == b'\n' { line += 1; nl = true; i += 1; continue; }
        if c == b' ' || c == b'\t' || c == b'\r' { i += 1; continue; }
        if c == b'/' && b.get(i + 1) == Some(&b'/') {
            while i < b.len() && b[i] != b'\n' { i += 1; }
            continue;
        }
        let start_line = line;
        let t = if c.is_ascii_digit() {
            let s = i;
            if c == b'0' && matches!(b.get(i + 1), Some(b'x') | Some(b'b')) {
                let radix = if b[i + 1] == b'x' { 16 } else { 2 };
                i += 2;
                let ds = i;
                while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') { i += 1; }
                let txt: String = src[ds..i].chars().filter(|c| *c != '_').collect();
                match i128::from_str_radix(&txt, radix) {
                    Ok(v) => Tok::Int(v),
                    Err(_) => return err(line, format!("숫자를 읽을 수 없음: {}", &src[s..i])),
                }
            } else {
                while i < b.len() && (b[i].is_ascii_digit() || b[i] == b'_') { i += 1; }
                let mut fl = false;
                if b.get(i) == Some(&b'.') && b.get(i + 1).map_or(false, |d| d.is_ascii_digit()) {
                    fl = true;
                    i += 1;
                    while i < b.len() && (b[i].is_ascii_digit() || b[i] == b'_') { i += 1; }
                }
                if matches!(b.get(i), Some(b'e') | Some(b'E')) {
                    let mut j = i + 1;
                    if matches!(b.get(j), Some(b'+') | Some(b'-')) { j += 1; }
                    if b.get(j).map_or(false, |d| d.is_ascii_digit()) {
                        fl = true;
                        while j < b.len() && b[j].is_ascii_digit() { j += 1; }
                        i = j;
                    }
                }
                let txt: String = src[s..i].chars().filter(|c| *c != '_').collect();
                if fl {
                    match txt.parse::<f64>() {
                        Ok(v) if v.is_finite() => Tok::Float(v),
                        _ => return err(line, format!("숫자가 너무 큼: {txt}")),
                    }
                } else {
                    match txt.parse::<i128>() {
                        Ok(v) => Tok::Int(v),
                        Err(_) => return err(line, format!("숫자가 너무 큼: {txt}")),
                    }
                }
            }
        } else if c == b'_' || c.is_ascii_alphabetic() || c >= 0x80 {
            let s = i;
            while i < b.len() {
                let ch = match src[i..].chars().next() { Some(ch) => ch, None => break };
                if ch == '_' || ch.is_alphanumeric() { i += ch.len_utf8(); } else { break; }
            }
            if s == i {
                return err(line, format!("알 수 없는 글자: {}", src[i..].chars().next().unwrap_or('?')));
            }
            let w = &src[s..i];
            match KW.iter().find(|k| **k == w) {
                Some(k) => Tok::P(k),
                None => Tok::Id(w.to_string()),
            }
        } else if c == b'"' {
            i += 1;
            let mut parts = Vec::new();
            let mut cur: Vec<u8> = Vec::new();
            loop {
                let Some(&ch) = b.get(i) else { return err(start_line, "문자열이 닫히지 않음") };
                match ch {
                    b'"' => { i += 1; break; }
                    b'\n' => return err(start_line, "문자열이 닫히지 않음. 줄바꿈은 \\n으로 쓸 것"),
                    b'\\' => {
                        let e = b.get(i + 1).copied().unwrap_or(0);
                        cur.push(match e {
                            b'n' => b'\n', b't' => b'\t', b'r' => b'\r', b'0' => 0,
                            b'"' => b'"', b'\\' => b'\\',
                            _ => return err(line, "모르는 이스케이프. \\n \\t \\r \\0 \\\" \\\\ 만 됨"),
                        });
                        i += 2;
                    }
                    b'{' if b.get(i + 1) == Some(&b'{') => { cur.push(b'{'); i += 2; }
                    b'}' if b.get(i + 1) == Some(&b'}') => { cur.push(b'}'); i += 2; }
                    b'{' => {
                        i += 1;
                        let s = i;
                        let mut depth = 1;
                        while i < b.len() && b[i] != b'\n' {
                            if b[i] == b'{' { depth += 1; }
                            if b[i] == b'}' { depth -= 1; if depth == 0 { break; } }
                            i += 1;
                        }
                        if b.get(i) != Some(&b'}') { return err(line, "문자열 안의 {가 닫히지 않음. 글자 {는 {{로 쓸 것"); }
                        if !cur.is_empty() { parts.push(StrPart::Lit(std::mem::take(&mut cur))); }
                        parts.push(StrPart::Code(src[s..i].to_string(), line));
                        i += 1;
                    }
                    b'}' => return err(line, "문자열 안의 글자 }는 }}로 쓸 것"),
                    _ => { cur.push(ch); i += 1; }
                }
            }
            if !cur.is_empty() || parts.is_empty() { parts.push(StrPart::Lit(cur)); }
            Tok::Str(parts)
        } else if c == b'\'' {
            // Byte literal: 'a' is a number.
            let (v, n) = match (b.get(i + 1), b.get(i + 2), b.get(i + 3)) {
                (Some(b'\\'), Some(e), Some(b'\'')) => (match e {
                    b'n' => b'\n', b't' => b'\t', b'r' => b'\r', b'0' => 0, b'\'' => b'\'', b'\\' => b'\\',
                    _ => return err(line, "모르는 이스케이프"),
                }, 4),
                (Some(ch), Some(b'\''), _) if *ch != b'\'' && *ch < 0x80 => (*ch, 3),
                _ => return err(line, "작은따옴표에는 영문·숫자·기호 한 글자만 됨"),
            };
            i += n;
            Tok::Int(v as i128)
        } else {
            for p in PUNCT {
                if src.as_bytes()[i..].starts_with(p.as_bytes()) {
                    i += p.len();
                    out.push(Token { t: Tok::P(p), line, nl });
                    nl = false;
                    continue 'outer;
                }
            }
            return err(line, format!("알 수 없는 글자: {}", c as char));
        };
        out.push(Token { t, line: start_line, nl });
        nl = false;
    }
    out.push(Token { t: Tok::Eof, line, nl: true });
    Ok(out)
}
