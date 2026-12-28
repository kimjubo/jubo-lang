use std::fmt::Write;
fn main() {
    let mut text = String::new(); let mut x: u32 = 12345;
    for _ in 0..6000000 { x = x.wrapping_mul(1103515245).wrapping_add(12345); text.push_str("w"); write!(text, "{}", (x >> 16) % 5000).unwrap(); text.push_str(" "); }
    let text = text.as_bytes(); let size = 16384;
    let mut starts = vec![0usize; size]; let mut ends = vec![0usize; size]; let mut counts = vec![0i64; size];
    for _ in 0..3 {
        let mut i = 0;
        while i < text.len() {
            let s = i; let mut h: u64 = 14695981039346656037;
            while text[i] != b' ' { h = (h ^ text[i] as u64).wrapping_mul(1099511628211); i += 1; }
            let mut k = (h & 16383) as usize;
            while counts[k] > 0 {
                let n = ends[k] - starts[k]; let mut same = n == i - s;
                if same { for q in 0..n { if text[starts[k] + q] != text[s + q] { same = false; break; } } }
                if same { break; }
                k = (k + 1) & 16383;
            }
            if counts[k] == 0 { starts[k] = s; ends[k] = i; }
            counts[k] += 1; i += 1;
        }
    }
    let mut used = 0; let mut most = 0; for c in &counts { if *c > 0 { used += 1; } most = most.max(*c); }
    println!("{} {}", used, most);
}
