; Load, compute, store. The only output of each function is memory.
target triple = "amdgcn-amd-amdhsa"

; One byte of global memory becomes a scaled word.
define void @load_compute_store(ptr addrspace(1) %dst, ptr addrspace(1) %src) #0 {
  %v = load i8, ptr addrspace(1) %src, align 1
  %z = zext i8 %v to i32
  %s = shl i32 %z, 4
  %a = add i32 %s, 3
  store i32 %a, ptr addrspace(1) %dst, align 4
  ret void
}

; The two constants become one.
define void @add_twice(ptr addrspace(1) %dst, ptr addrspace(1) %src) #0 {
  %v = load i32, ptr addrspace(1) %src, align 4
  %a = add i32 %v, 7
  %b = add i32 %a, 9
  store i32 %b, ptr addrspace(1) %dst, align 4
  ret void
}

attributes #0 = { nounwind "target-cpu"="gfx900" }
