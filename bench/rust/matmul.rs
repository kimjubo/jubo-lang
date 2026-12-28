fn main() {
    let n = std::hint::black_box(700usize);
    let mut a = vec![vec![0.0f64; n]; n]; let mut b = vec![vec![0.0f64; n]; n]; let mut c = vec![vec![0.0f64; n]; n];
    for i in 0..n { for j in 0..n { a[i][j] = (i * j % 7) as f64 + 0.5; b[i][j] = ((i + j) % 5) as f64 - 1.0; } }
    for _ in 0..3 { for i in 0..n { for k in 0..n { let x = a[i][k]; for j in 0..n { c[i][j] += x * b[k][j]; } } } }
    let mut t = 0.0; for i in 0..n { t += c[i][i]; }
    println!("{}", t as i64);
}
