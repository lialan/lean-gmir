; RUN: llc -mtriple=aarch64 -global-isel -global-isel-abort=1 < %s
define i32 @and_zext(i32 %x) {
  %tr = trunc i32 %x to i8
  %r = zext i8 %tr to i32
  ret i32 %r
}

define i32 @narrow(i32 %x, i32 %y) {
  %lo = trunc i32 %x to i8
  %hi = trunc i32 %y to i8
  %sum = add i8 %lo, %hi
  %r = zext i8 %sum to i32
  ret i32 %r
}
