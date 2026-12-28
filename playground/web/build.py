import json,base64
ex=[("맵과 제네릭", '''// 새 기능: 해시 맵과 타입 공용 함수
struct Pair<A, B> { name: A, value: B }

fn ranked<K>(m: Map<K, i64>) -> [Pair<K, i64>] {
    var out: [Pair<K, i64>] = []
    for k, v in m { push(mut out, Pair { name: clone(k), value: v }) }
    for i in 1..len(out) {
        var j = i
        while j > 0 && out[j - 1].value < out[j].value {
            swap(mut out, j, j - 1)
            j -= 1
        }
    }
    return out
}

fn main() {
    var count: Map<str, i64> = map()
    for w in ["사과", "배", "사과", "감", "사과", "감"] {
        add(mut count, w, 1)
    }
    for i, p in ranked(count) {
        print("{i + 1}위 {p.name}: {p.value}개")
    }
    print("수박은", get_or(count, "수박", 0))
    print(count["참외"])   // 없는 열쇠: 이유와 줄 번호를 알리고 멈춤
}
'''),("만델브로트", '''// 글자로 그리는 만델브로트 집합
fn main() {
    let shades = " .:-=+*#%@"
    for row in 0..24 {
        var line = ""
        for col in 0..48 {
            let cx = col as f64 / 48.0 * 3.2 - 2.3
            let cy = row as f64 / 24.0 * 2.4 - 1.2
            var x = 0.0
            var y = 0.0
            var n = 0
            while n < 90 && x * x + y * y < 4.0 {
                let t = x * x - y * y + cx
                y = 2.0 * x * y + cy
                x = t
                n += 1
            }
            push(mut line, shades[n / 10])
        }
        print(line)
    }
}
'''),("인사", '''fn main() {
    let name = "주보"
    print("안녕, {name}!")
    for i in 1..10 {
        print("7 x {i} = {7 * i}")
    }
}
'''),("정렬과 배열", '''// mut는 "이 함수가 값을 바꾼다"는 표시다.
fn sort(mut a: [i64]) {
    for i in 1..len(a) {
        var j = i
        while j > 0 && a[j - 1] > a[j] {
            swap(mut a, j, j - 1)
            j -= 1
        }
    }
}

fn main() {
    var a = [42, 7, 19, 3, 88, 1]
    let before = clone(a)
    sort(mut a)
    for x in a { write(x, " ") }
    print()
    print("원본 첫 값:", before[0], "합계:", sum(a))
}
'''),("도형 넓이", '''struct Size { w: f64, h: f64 }

enum Shape {
    Circle(f64),
    Rect(Size),
    Group([Shape]),
}

fn area(s: Shape) -> f64 {
    match s {
        Circle(r) => return 3.141592653589793 * r * r
        Rect(z) => return z.w * z.h
        Group(items) => {
            var total = 0.0
            for i in items { total += area(i) }
            return total
        }
    }
}

fn main() {
    let poster = Shape.Group([
        Shape.Circle(2.0),
        Shape.Rect(Size { w: 3.0, h: 4.5 }),
    ])
    print("넓이:", area(poster))
}
'''),("막히는 코드", '''// 일부러 틀린 코드. 실행하면 Jubo가 막고 이유를 알려 준다.
// 고치는 법: 7번째 줄을 let b = clone(a) 로 바꿀 것.

fn main() {
    let a = [1, 2, 3]
    // a를 b에 넘기면 a는 비어 있다.
    let b = a
    print(len(a), len(b))
}
'''),("범위 밖 접근", '''// 배열 밖을 읽으면 이상한 값을 주지 않고 그 자리에서 멈춘다.
fn main() {
    let a = [10, 20, 30]
    for i in 0..5 {
        print("a[{i}] =", a[i])
    }
}
''')]
ex.insert(1, ex.pop(0))
html=open('page.html').read().replace('/*EX*/[]',json.dumps([{"n":n,"c":c} for n,c in ex],ensure_ascii=False).replace('</','<\\/'))
open('index.html','w').write(html)
