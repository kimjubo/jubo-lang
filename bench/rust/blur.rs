fn blur(src: &[i32], dst: &mut [i32], w: usize, h: usize) {
    for y in 1..h - 1 { for x in 1..w - 1 {
        let i = y * w + x;
        dst[i] = (src[i - w - 1] + src[i - w] * 2 + src[i - w + 1] + src[i - 1] * 2 + src[i] * 4 + src[i + 1] * 2 + src[i + w - 1] + src[i + w] * 2 + src[i + w + 1]) / 16;
    } }
}
fn main() {
    let (w, h) = std::hint::black_box((2000usize, 1500usize));
    let mut a = vec![0i32; w * h]; let mut b = vec![0i32; w * h];
    for i in 0..w * h { a[i] = ((i * 7919) % 65521) as i32; }
    for _ in 0..60 { blur(&a, &mut b, w, h); blur(&b, &mut a, w, h); }
    println!("{}", a.iter().map(|x| *x as i64).sum::<i64>());
}
