use std::collections::HashMap;
fn next(x: u64) -> u64 { let mut y = x ^ (x << 13); y ^= y >> 7; y ^ (y << 17) }
fn main() {
    let mut m: HashMap<u64, i64> = HashMap::new(); let mut x: u64 = 88172645463325252;
    for _ in 0..6000000 { x = next(x); *m.entry(x % 1000003).or_insert(0) += 1; }
    let (mut hits, mut total) = (0, 0);
    for _ in 0..12000000 { x = next(x); let n = m.get(&(x % 2000003)).copied().unwrap_or(0); if n > 0 { hits += 1; } total += n; }
    let mut gone = 0;
    for i in 0..600000u64 { if m.remove(&(i * 3)).is_some() { gone += 1; } }
    // std's map has no order, so the ordered mix of the others becomes a plain sum here.
    let mut mix = 0i64; for (k, v) in &m { mix = (mix + *k as i64 * v) & 1073741823; }
    println!("{} {} {} {} {}", hits, total, gone, m.len(), mix);
}
