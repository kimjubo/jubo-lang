fn main() {
    let n = std::hint::black_box(1600i64); let mut inside = 0i64;
    for py in 0..n { for px in 0..n {
        let cx = px as f64 / n as f64 * 3.0 - 2.0; let cy = py as f64 / n as f64 * 2.0 - 1.0;
        let (mut x, mut y, mut k) = (0.0f64, 0.0f64, 0);
        while k < 300 && x * x + y * y <= 4.0 { let t = x * x - y * y + cx; y = 2.0 * x * y + cy; x = t; k += 1; }
        if k == 300 { inside += 1; }
    } }
    println!("{}", inside);
}
