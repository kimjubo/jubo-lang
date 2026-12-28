fn main() {
    let n = std::hint::black_box(100000000usize);
    let mut s = vec![true; n + 1]; s[0] = false; s[1] = false;
    let mut i = 2;
    while i * i <= n { if s[i] { let mut j = i * i; while j <= n { s[j] = false; j += i; } } i += 1; }
    let mut c = 0i64; for x in &s { if *x { c += 1; } }
    println!("{}", c);
}
