target triple = "amdgpu11.00-amd-amdhsa"

define {i64,i64} @and_sub(i64 noundef %x) {
  %m = and i64 %x, 15
  %s = sub i64 %x, %m
  %p = insertvalue {i64,i64} poison, i64 %m, 0
  %r = insertvalue {i64,i64} %p, i64 %s, 1
  ret {i64,i64} %r
}
