; Production-style GPU kernels. Keep all results visible through global stores.
target triple = "amdgcn-amd-amdhsa"

declare i32 @llvm.amdgcn.workitem.id.x()
declare i32 @llvm.ctlz.i32(i32, i1 immarg)
declare float @llvm.fma.f32(float, float, float)

define amdgpu_kernel void @pack_channels(ptr addrspace(1) %in, ptr addrspace(1) %out) {
entry:
  %lane = call i32 @llvm.amdgcn.workitem.id.x()
  %p = getelementptr <4 x i16>, ptr addrspace(1) %in, i32 %lane
  %v = load <4 x i16>, ptr addrspace(1) %p, align 2
  %scaled = lshr <4 x i16> %v, <i16 8, i16 8, i16 8, i16 8>
  %channels = trunc <4 x i16> %scaled to <4 x i8>
  %dst = getelementptr <4 x i8>, ptr addrspace(1) %out, i32 %lane
  store <4 x i8> %channels, ptr addrspace(1) %dst, align 1
  ret void
}

define amdgpu_kernel void @affine_u8(ptr addrspace(1) %in, ptr addrspace(1) %out, float %gain, float %bias) {
entry:
  %lane = call i32 @llvm.amdgcn.workitem.id.x()
  %p = getelementptr i32, ptr addrspace(1) %in, i32 %lane
  %v = load i32, ptr addrspace(1) %p, align 4
  %byte = lshr i32 %v, 24
  %f = uitofp i32 %byte to float
  %result = call float @llvm.fma.f32(float %gain, float %f, float %bias)
  %dst = getelementptr float, ptr addrspace(1) %out, i32 %lane
  store float %result, ptr addrspace(1) %dst, align 4
  ret void
}

define amdgpu_kernel void @histogram_bin(ptr addrspace(1) %in, ptr addrspace(1) %out, i32 %n) {
entry:
  %lane = call i32 @llvm.amdgcn.workitem.id.x()
  %valid = icmp ult i32 %lane, %n
  br i1 %valid, label %compute, label %exit
compute:
  %p = getelementptr i32, ptr addrspace(1) %in, i32 %lane
  %v = load i32, ptr addrspace(1) %p, align 4
  %lz = call i32 @llvm.ctlz.i32(i32 %v, i1 false)
  %bin = sub i32 32, %lz
  %dst = getelementptr i32, ptr addrspace(1) %out, i32 %lane
  store i32 %bin, ptr addrspace(1) %dst, align 4
  br label %exit
exit:
  ret void
}
