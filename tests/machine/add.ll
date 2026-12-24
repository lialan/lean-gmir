target triple = "amdgcn-amd-amdhsa"
define <3 x i32> @sum(i32 %a, i32 %b) {
  %sum = add i32 %a, %b
  %x = insertelement <3 x i32> poison, i32 %a, i32 0
  %y = insertelement <3 x i32> %x, i32 %b, i32 1
  %z = insertelement <3 x i32> %y, i32 %sum, i32 2
  ret <3 x i32> %z
}
