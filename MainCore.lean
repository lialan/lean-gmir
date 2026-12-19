import GMIR.Worker

/-- The `gmir-core` executable: generic GMIR, no hardware library. -/
def main : List String → IO UInt32 := mainWith .generic
