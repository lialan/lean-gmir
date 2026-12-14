target triple = "amdgpu11.00-amd-amdhsa"

define i32 @xor_known_zero(i32 %a, i32 %b, i32 %c) {
  %p = shl i32 %b, 16
  %q = lshr i32 %c, 16
  %z = and i32 %p, %q
  %r = xor i32 %a, %z
  ret i32 %r
}
