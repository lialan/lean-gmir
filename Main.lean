import AMDGCN
import GMIR.Worker

/-- The `gmir` executable with the AMDGPU intrinsics. -/
def main : List String → IO UInt32 := mainWith ⟨AMDGCN.request, AMDGCN.decode, AMDGCN.names⟩
