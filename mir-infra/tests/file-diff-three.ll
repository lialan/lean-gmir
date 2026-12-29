; RUN: llc -mtriple=aarch64-linux-gnu -global-isel -global-isel-abort=1 %s
; Each legalized value feeds the next region through an unchanged addition.
define i32 @three(i32 %x, i32 %y) {
  %lo = trunc i32 %x to i8
  %a = zext i8 %lo to i32
  %sum = add i32 %a, %y
  %hi = trunc i32 %sum to i16
  %b = zext i16 %hi to i32
  %result = add i32 %b, %y
  %bit = trunc i32 %result to i1
  %c = zext i1 %bit to i32
  %last = add i32 %c, %y
  ret i32 %last
}
