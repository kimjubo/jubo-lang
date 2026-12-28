enum Tree { Leaf, Node(Box<[Tree; 2]>) }
fn make(d: i64) -> Tree { if d == 0 { return Tree::Leaf } Tree::Node(Box::new([make(d - 1), make(d - 1)])) }
fn count(t: &Tree) -> i64 { match t { Tree::Leaf => 1, Tree::Node(k) => 1 + count(&k[0]) + count(&k[1]) } }
fn main() { let mut t = 0; for _ in 0..200 { t += count(&make(std::hint::black_box(16))); } println!("{}", t); }
