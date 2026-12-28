; RUN: llc -mtriple=aarch64-linux-gnu -global-isel -global-isel-abort=1 %s
; Two distinct legalization regions separated by an unchanged consumer.
define i32 @chain(i32 %x, i32 %y) {
  %lo = trunc i32 %x to i8
  %a = zext i8 %lo to i32
  %sum = add i32 %a, %y
  %hi = trunc i32 %sum to i16
  %b = zext i16 %hi to i32
  %result = add i32 %b, %y
  ret i32 %result
}
