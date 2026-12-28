; Hash and equality of text. From this C, by clang -O2:
; #include <stdint.h>
; #include <string.h>
; static inline uint64_t r8(const uint8_t*p){uint64_t w;memcpy(&w,p,8);return w;}
; static inline uint64_t r4(const uint8_t*p){uint32_t w;memcpy(&w,p,4);return w;}
; uint64_t hash(const uint8_t *p, int64_t n) {
;     const uint64_t K1 = 0x9E3779B97F4A7C15u, K2 = 0xD6E8FEB86659FD93u;
;     uint64_t h = (uint64_t)n * K1;
;     if (n >= 8) {
;         const uint8_t *e = p + n - 8;
;         for (; p < e; p += 8) { h = (h ^ r8(p)) * K1; h ^= h >> 32; }
;         h = (h ^ r8(e)) * K1;
;     } else if (n >= 4) h = (h ^ (r4(p) | r4(p + n - 4) << 32)) * K1;
;     else if (n > 0) h = (h ^ (p[0] | (uint64_t)p[n >> 1] << 8 | (uint64_t)p[n - 1] << 16)) * K1;
;     h ^= h >> 32;
;     return h * K2;
; }
; _Bool same(const uint8_t *a, const uint8_t *b, int64_t n) {
;     if (n > 64) return !memcmp(a, b, (size_t)n);
;     if (n >= 8) {
;         int64_t i = 0;
;         for (; i < n - 8; i += 8) if (r8(a + i) != r8(b + i)) return 0;
;         return r8(a + n - 8) == r8(b + n - 8);
;     }
;     if (n >= 4) return r4(a) == r4(b) && r4(a + n - 4) == r4(b + n - 4);
;     if (n <= 0) return 1;
;     return a[0] == b[0] && a[n >> 1] == b[n >> 1] && a[n - 1] == b[n - 1];
; }
define internal i64 @jb.hash(ptr readonly %0, i64 %1) nounwind inlinehint {
  %3 = mul i64 %1, -7046029254386353131
  %4 = icmp sgt i64 %1, 7
  br i1 %4, label %5, label %24

5:
  %6 = getelementptr inbounds i8, ptr %0, i64 %1
  %7 = getelementptr inbounds i8, ptr %6, i64 -8
  %8 = icmp ugt ptr %7, %0
  br i1 %8, label %9, label %19

9:
  %10 = phi ptr [ %17, %9 ], [ %0, %5 ]
  %11 = phi i64 [ %16, %9 ], [ %3, %5 ]
  %12 = load i64, ptr %10, align 1
  %13 = xor i64 %12, %11
  %14 = mul i64 %13, -7046029254386353131
  %15 = lshr i64 %14, 32
  %16 = xor i64 %15, %14
  %17 = getelementptr inbounds i8, ptr %10, i64 8
  %18 = icmp ult ptr %17, %7
  br i1 %18, label %9, label %19

19:
  %20 = phi i64 [ %3, %5 ], [ %16, %9 ]
  %21 = load i64, ptr %7, align 1
  %22 = xor i64 %21, %20
  %23 = mul i64 %22, -7046029254386353131
  br label %56

24:
  %25 = icmp sgt i64 %1, 3
  br i1 %25, label %26, label %37

26:
  %27 = load i32, ptr %0, align 1
  %28 = zext i32 %27 to i64
  %29 = getelementptr inbounds i8, ptr %0, i64 %1
  %30 = getelementptr inbounds i8, ptr %29, i64 -4
  %31 = load i32, ptr %30, align 1
  %32 = zext i32 %31 to i64
  %33 = shl nuw i64 %32, 32
  %34 = or i64 %33, %28
  %35 = xor i64 %34, %3
  %36 = mul i64 %35, -7046029254386353131
  br label %56

37:
  %38 = icmp sgt i64 %1, 0
  br i1 %38, label %39, label %56

39:
  %40 = load i8, ptr %0, align 1
  %41 = zext i8 %40 to i64
  %42 = lshr i64 %1, 1
  %43 = getelementptr inbounds i8, ptr %0, i64 %42
  %44 = load i8, ptr %43, align 1
  %45 = zext i8 %44 to i64
  %46 = shl nuw nsw i64 %45, 8
  %47 = or i64 %46, %41
  %48 = getelementptr i8, ptr %0, i64 %1
  %49 = getelementptr i8, ptr %48, i64 -1
  %50 = load i8, ptr %49, align 1
  %51 = zext i8 %50 to i64
  %52 = shl nuw nsw i64 %51, 16
  %53 = or i64 %47, %52
  %54 = xor i64 %53, %3
  %55 = mul i64 %54, -7046029254386353131
  br label %56

56:
  %57 = phi i64 [ %23, %19 ], [ %36, %26 ], [ %55, %39 ], [ %3, %37 ]
  %58 = lshr i64 %57, 32
  %59 = xor i64 %58, %57
  %60 = mul i64 %59, -2960836687051489901
  ret i64 %60
}
define internal i1 @jb.same(ptr nocapture readonly %0, ptr nocapture readonly %1, i64 %2) nounwind inlinehint {
  %4 = icmp sgt i64 %2, 64
  br i1 %4, label %5, label %8

5:
  %6 = call i32 @memcmp(ptr %0, ptr %1, i64 %2)
  %7 = icmp eq i32 %6, 0
  br label %65

8:
  %9 = icmp sgt i64 %2, 7
  br i1 %9, label %10, label %31

10:
  %11 = add nsw i64 %2, -8
  %12 = icmp eq i64 %2, 8
  br i1 %12, label %23, label %16

13:
  %14 = add nuw nsw i64 %17, 8
  %15 = icmp slt i64 %14, %11
  br i1 %15, label %16, label %23

16:
  %17 = phi i64 [ %14, %13 ], [ 0, %10 ]
  %18 = getelementptr inbounds i8, ptr %0, i64 %17
  %19 = load i64, ptr %18, align 1
  %20 = getelementptr inbounds i8, ptr %1, i64 %17
  %21 = load i64, ptr %20, align 1
  %22 = icmp eq i64 %19, %21
  br i1 %22, label %13, label %65

23:
  %24 = getelementptr inbounds i8, ptr %0, i64 %2
  %25 = getelementptr inbounds i8, ptr %24, i64 -8
  %26 = load i64, ptr %25, align 1
  %27 = getelementptr inbounds i8, ptr %1, i64 %2
  %28 = getelementptr inbounds i8, ptr %27, i64 -8
  %29 = load i64, ptr %28, align 1
  %30 = icmp eq i64 %26, %29
  br label %65

31:
  %32 = icmp sgt i64 %2, 3
  br i1 %32, label %33, label %45

33:
  %34 = load i32, ptr %0, align 1
  %35 = load i32, ptr %1, align 1
  %36 = icmp eq i32 %34, %35
  br i1 %36, label %37, label %65

37:
  %38 = getelementptr inbounds i8, ptr %0, i64 %2
  %39 = getelementptr inbounds i8, ptr %38, i64 -4
  %40 = load i32, ptr %39, align 1
  %41 = getelementptr inbounds i8, ptr %1, i64 %2
  %42 = getelementptr inbounds i8, ptr %41, i64 -4
  %43 = load i32, ptr %42, align 1
  %44 = icmp eq i32 %40, %43
  br label %65

45:
  %46 = icmp slt i64 %2, 1
  br i1 %46, label %65, label %47

47:
  %48 = load i8, ptr %0, align 1
  %49 = load i8, ptr %1, align 1
  %50 = icmp eq i8 %48, %49
  br i1 %50, label %51, label %65

51:
  %52 = lshr i64 %2, 1
  %53 = getelementptr inbounds i8, ptr %0, i64 %52
  %54 = load i8, ptr %53, align 1
  %55 = getelementptr inbounds i8, ptr %1, i64 %52
  %56 = load i8, ptr %55, align 1
  %57 = icmp eq i8 %54, %56
  br i1 %57, label %58, label %65

58:
  %59 = add nsw i64 %2, -1
  %60 = getelementptr inbounds i8, ptr %0, i64 %59
  %61 = load i8, ptr %60, align 1
  %62 = getelementptr inbounds i8, ptr %1, i64 %59
  %63 = load i8, ptr %62, align 1
  %64 = icmp eq i8 %61, %63
  br label %65

65:
  %66 = phi i1 [ %7, %5 ], [ %30, %23 ], [ false, %33 ], [ %44, %37 ], [ true, %45 ], [ false, %51 ], [ false, %47 ], [ %64, %58 ], [ false, %16 ]
  ret i1 %66
}
