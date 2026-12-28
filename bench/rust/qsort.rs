fn qsort(a: &mut [i64], mut lo: i64, mut hi: i64) {
    while hi - lo > 16 {
        let p = a[((lo + hi) / 2) as usize]; let mut i = lo; let mut j = hi;
        while i <= j {
            while a[i as usize] < p { i += 1; } while a[j as usize] > p { j -= 1; }
            if i <= j { a.swap(i as usize, j as usize); i += 1; j -= 1; }
        }
        if j - lo < hi - i { qsort(a, lo, j); lo = i; } else { qsort(a, i, hi); hi = j; }
    }
    for k in lo + 1..hi + 1 { let v = a[k as usize]; let mut m = k; while m > lo && a[(m - 1) as usize] > v { a[m as usize] = a[(m - 1) as usize]; m -= 1; } a[m as usize] = v; }
}
fn main() {
    let n = std::hint::black_box(20000000usize);
    let mut a = vec![0i64; n]; let mut x: u64 = 88172645463325252;
    for i in 0..n { x ^= x << 13; x ^= x >> 7; x ^= x << 17; a[i] = (x >> 1) as i64; }
    qsort(&mut a, 0, n as i64 - 1);
    let mut h = 0i64; for i in 0..n { h = h.wrapping_mul(31).wrapping_add(a[i]); }
    println!("{}", h);
}
