import GMIR.AArch64
import GMIR.Mips
import GMIR.BitTest
import GMIR.AMDGPUState
import GMIR.FPRefine
import GMIR.FloatScale
import GMIR.WaveExit
import GMIR.BFloatLower
import GMIR.BFloat64
import GMIR.ScalableInsert
import GMIR.Freeze
import GMIR.HalfPack
import GMIR.FixedWide
import GMIR.WidenRotate
import GMIR.Transfer
import GMIR.Quote
import GMIR.Lanes
import GMIR.Choices
import GMIR.Logic
import GMIR.Joint
import GMIR.Catalog
import GMIR.Integer
import GMIR.Tuples
import GMIR.Fixed
import GMIR.Flagged
import GMIR.Shifts
import GMIR.Compare
import GMIR.Float
import GMIR.RoundTrip
import GMIR.Queries
import GMIR.Extended
import GMIR.MaskFolds
import GMIR.LowBits
import GMIR.Parts
import GMIR.Folds
import GMIR.Narrow
import GMIR.Cover
import GMIR.Combine
import GMIR.Trailing
import GMIR.GuardedSelect
import GMIR.BitShift
import GMIR.CountRules
import GMIR.FieldRules
def GMIR.checkedRules := GMIR.catalog ++ GMIR.integers ++ GMIR.tuples ++
  GMIR.fixedCasts ++ GMIR.fixedSelects ++ GMIR.flagless ++ GMIR.shifts ++ GMIR.comparisons ++ GMIR.conversions ++ GMIR.extended ++ GMIR.maskFolds ++ GMIR.lowRules ++ GMIR.parts ++ GMIR.folds ++ GMIR.narrow ++
  [8,16,32,64].flatMap GMIR.coverFolds ++ GMIR.combined ++ GMIR.trailingRules ++ GMIR.selectRules ++
  GMIR.bitAdds ++ GMIR.bitXors ++ GMIR.Binary32.roundTrips ++ [1,8,16,32,64].flatMap GMIR.countRules ++
  [1,8,16,32,64,128].flatMap GMIR.fieldRules
