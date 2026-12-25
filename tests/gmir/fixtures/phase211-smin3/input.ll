target triple = "amdgcn-amd-amdhsa"

declare i16 @llvm.smin.i16(i16, i16)
declare i32 @llvm.smin.i32(i32, i32)

define i32 @min16(i32 %a, i32 %b, i32 %c) {
  %x = trunc i32 %a to i16
  %y = trunc i32 %b to i16
  %z = trunc i32 %c to i16
  %t = call i16 @llvm.smin.i16(i16 %x, i16 %y)
  %r = call i16 @llvm.smin.i16(i16 %t, i16 %z)
  %out = sext i16 %r to i32
  ret i32 %out
}

define i32 @min32(i32 %a, i32 %b, i32 %c) {
  %t = call i32 @llvm.smin.i32(i32 %a, i32 %b)
  %r = call i32 @llvm.smin.i32(i32 %t, i32 %c)
  ret i32 %r
}
