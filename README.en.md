# Jubo

[한국어](README.md) | **English**

A small, fast, safe programming language. The compiler is written in Rust with no `unsafe` code and generates native code through LLVM. Runtime support (output, files, memory, threads) is one small C file.

```jubo
// file: hello.jubo
fn main() {
    let name = "Jubo"
    print("Hello, {name}!")
}
```

```text
> jubo run hello.jubo
Hello, Jubo!
```

**Good to know first:** compiler messages, runtime errors and the full guide are in Korean only for now. The [detailed guide](docs/사용법.md) covers installation, the whole language and the common errors.

## Try it on Windows

1. Press the green **Code** button, then **Download ZIP**. Extract it to `C:\jubo`.
2. In Command Prompt:

```bat
cd C:\jubo
bin\jubo.exe interp examples\hello.jubo
```

`interp` uses the built-in interpreter, which is slow but needs nothing else. The fast commands, `run` and `build`, need clang 16 or newer. On Windows, [llvm-mingw](https://github.com/mstorsjo/llvm-mingw) is recommended because it bundles everything needed:

```bat
winget install --id MartinStorsjo.LLVM-MinGW.UCRT --exact
```

If Jubo cannot find clang, set `JUBO_CLANG` to the full path of `clang.exe`.

**Not checked on a real Windows PC yet.** The Windows build has only been run under Wine, and the winget step above has not been tried.

## Other systems

- **Linux (64-bit):** `sudo apt install clang`, then `bin/jubo-linux run examples/hello.jubo`.
- **macOS:** no prebuilt binary. Run `xcode-select --install`, then build from source. Not checked.
- **From source:** `cargo build --release`. There are no dependencies to download.

## Commands

| Command | What it does | Needs clang |
|---|---|---|
| `jubo run file.jubo [args...]` | compile and run | yes |
| `jubo build file.jubo [-o name]` | make an executable | yes |
| `jubo check file.jubo` | report errors only | no |
| `jubo test file.jubo` | run `test` blocks | no |
| `jubo interp file.jubo [args...]` | run in the interpreter (slow) | no |
| `jubo ir file.jubo` | show the LLVM IR | yes |

`build` targets the CPU of your own machine by default. Add `--cpu generic` for executables you give to other people.

## The language in one example

```jubo
// file: tour.jubo
struct Item { name: str, price: i64 }

enum Shape { Dot, Circle(f64), Rect(f64, f64) }

fn area(s: Shape) -> f64 {
    match s {                         // every case must be handled
        Dot => return 0.0
        Circle(r) => return 3.14 * r * r
        Rect(w, h) => return w * h
    }
}

fn largest<T>(a: [T]) -> T {          // generic
    var best = 0
    for i, x in a { if x > a[best] { best = i } }
    return clone(a[best])
}

fn raise(mut items: [Item], by: i64) {  // mut: changes the caller's value
    for i in 0..len(items) { items[i].price += by }
}

fn main() {
    var items = [Item { name: "pen", price: 3 }, Item { name: "book", price: 12 }]
    raise(mut items, 1)
    print(items[0].name, items[0].price)

    print(area(Shape.Rect(2.0, 3.0)), largest([3, 9, 2]), largest(["a", "c", "b"]))

    var count: Map<str, i64> = map()  // keeps insertion order
    for w in ["a", "b", "a"] { add(mut count, w, 1) }
    for word, n in count { write(word, "=", n, " ") }
    print()

    var squares = [0; 1000]
    par for i in 0..len(squares) { squares[i] = i * i }   // runs on several cores
    print(sum(squares))
}
```

```text
> jubo run tour.jubo
pen 4
6.0 9 c
a=2 b=1 
332833500
```

- **Ownership:** strings, arrays, maps and types that contain them have one owner. `let b = a` moves the value, and using `a` afterwards is a compile error. Write `clone(a)` to keep both.
- **Parameters:** `a: T` borrows for reading, `mut a: T` borrows for changing, `own a: T` takes the value.
- **Several files:** `use cart` loads `cart.jubo` next to the main file, used as `cart.name`. Names starting with `_` stay private to their file.
- **Failures:** integer overflow, a bad index, division by zero or a missing map key stops the program with a reason and a line number (exit code 101).
- **The outside world:** `list_dir`, `exists`, `try_read`, `env`, `now`, `run(file, [args], dir)` and `open_url` never stop the program. They return `None` or `false` when something fails. `run` does not wait for the program it starts.

## Compared with Blood

Jubo was designed with [Blood](https://github.com/anomalyco/blood) as its reference.

- **Shared:** no garbage collector, no lifetime annotations, `mut` marked at the call, overflow checks in release builds.
- **Different:** references cannot be stored in variables or structs, so there is no syntax for code that points at freed memory.
- **Speed:** Jubo passes its no-overlap guarantee on to LLVM, and simple loops do their safety checks once, before the loop starts.

Median times in seconds for the same algorithms, measured alternately against Blood v0.0.25 with Jubo 0.2.0. They come from one virtual machine and vary by about 10% between runs. The test programs and the Blood versions were written for this project, so a Blood expert could get different results.

| Task | Jubo | Blood |
|---|---|---|
| Matrix multiply | 0.37 | 1.19 |
| Image blur | 0.46 | 1.31 |
| Build and count trees | 0.13 | 0.34 |
| Recursive calls | 1.94 | 3.61 |
| Map with integer keys | 0.93 | 1.19 |
| Map, word count | 0.31 | 0.35 |
| Sort | 2.24 | 2.51 |
| Hand-written word table | 0.37 | 0.41 |
| Prime sieve | 1.37 | 1.39 |
| Mandelbrot | 0.59 | 0.59 |
| Planet motion (n-body) | 0.99 | 0.98 |

## How it is tested

- `tests/fuzz.py` generates random programs and compares native code with the reference interpreter. `--asan` also looks for memory errors and leaks.
- `tests/mapmodel.py` applies the same operations to a Jubo map and a Python dict and compares the answers.
- `tests/docs.py` runs every example in the documentation and compares the output.
- `tests/run.sh` checks code that must be rejected, code that must stop, and the examples.
- `bench/` holds the same algorithms in Jubo, Rust and Blood.

## What is missing

Closures, constraints on generic types, package management, networking and graphical interfaces. This is version 0.3.0 and the syntax may change. Nobody outside the project has reviewed it, so do not use it for anything important.

## License

There is no license file yet. You can read the code here, but no permission to reuse it has been given.
