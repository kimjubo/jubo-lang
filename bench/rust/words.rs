use std::collections::HashMap; use std::fmt::Write;
fn main() {
    let mut text = String::new(); let mut x: u32 = 12345;
    for _ in 0..4000000 { x = x.wrapping_mul(1103515245).wrapping_add(12345); text.push_str("word"); write!(text, "{}", (x >> 12) % 100000).unwrap(); text.push_str(" "); }
    let mut m: HashMap<String, i64> = HashMap::new(); let b = text.as_bytes(); let mut i = 0;
    while i < b.len() {
        let s = i; while b[i] != b' ' { i += 1; }
        let w = &text[s..i];
        if let Some(c) = m.get_mut(w) { *c += 1; } else { m.insert(w.to_string(), 1); }
        i += 1;
    }
    let (mut most, mut mix) = (0, 0i64); for (k, v) in &m { most = most.max(*v); mix = (mix + k.len() as i64 * v) & 1073741823; }
    println!("{} {} {}", m.len(), most, mix);
}
