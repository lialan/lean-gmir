; Copies, moves and fills of a fixed length. The legalizer writes each of them as loads and stores.
target triple = "amdgcn-amd-amdhsa"

declare void @llvm.memcpy.p1.p1.i64(ptr addrspace(1), ptr addrspace(1), i64, i1)
declare void @llvm.memcpy.p1.p4.i64(ptr addrspace(1), ptr addrspace(4), i64, i1)
declare void @llvm.memcpy.p3.p1.i32(ptr addrspace(3), ptr addrspace(1), i32, i1)
declare void @llvm.memcpy.inline.p1.p1.i64(ptr addrspace(1), ptr addrspace(1), i64, i1)
declare void @llvm.memmove.p1.p1.i64(ptr addrspace(1), ptr addrspace(1), i64, i1)
declare void @llvm.memset.p1.i64(ptr addrspace(1), i8, i64, i1)

define void @copy_word(ptr addrspace(1) %dst, ptr addrspace(1) %src) #0 {
  call void @llvm.memcpy.p1.p1.i64(ptr addrspace(1) align 4 %dst, ptr addrspace(1) align 4 %src, i64 8, i1 false)
  ret void
}

define void @copy_local(ptr addrspace(3) %dst, ptr addrspace(1) %src) #0 {
  call void @llvm.memcpy.p3.p1.i32(ptr addrspace(3) align 4 %dst, ptr addrspace(1) align 4 %src, i32 8, i1 false)
  ret void
}

define void @copy_inline(ptr addrspace(1) %dst, ptr addrspace(1) %src) #0 {
  call void @llvm.memcpy.inline.p1.p1.i64(ptr addrspace(1) align 4 %dst, ptr addrspace(1) align 4 %src, i64 8, i1 false)
  ret void
}

define void @move_word(ptr addrspace(1) %dst, ptr addrspace(1) %src) #0 {
  call void @llvm.memmove.p1.p1.i64(ptr addrspace(1) align 4 %dst, ptr addrspace(1) align 4 %src, i64 8, i1 false)
  ret void
}

define void @fill_word(ptr addrspace(1) %dst, i8 %b) #0 {
  call void @llvm.memset.p1.i64(ptr addrspace(1) align 4 %dst, i8 %b, i64 4, i1 false)
  ret void
}

define void @fill_zero(ptr addrspace(1) %dst) #0 {
  call void @llvm.memset.p1.i64(ptr addrspace(1) align 4 %dst, i8 0, i64 8, i1 false)
  ret void
}

; Two accesses. The address of the second one is an `inbounds` addition, which has no meaning in the model yet.
define void @copy_two_accesses(ptr addrspace(1) %dst, ptr addrspace(1) %src) #0 {
  call void @llvm.memcpy.p1.p1.i64(ptr addrspace(1) align 4 %dst, ptr addrspace(1) align 4 %src, i64 16, i1 false)
  ret void
}

; The load from constant memory is `dereferenceable invariant`. These attributes have no meaning in the model yet.
define void @copy_constant(ptr addrspace(1) %dst, ptr addrspace(4) %src) #0 {
  call void @llvm.memcpy.p1.p4.i64(ptr addrspace(1) align 4 %dst, ptr addrspace(4) align 4 %src, i64 8, i1 false)
  ret void
}

attributes #0 = { nounwind "target-cpu"="gfx900" }
