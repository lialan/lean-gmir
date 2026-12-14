import GMIR.Logic
import GMIR.Joint
import GMIR.Catalog
import GMIR.Integer
import GMIR.Tuples
import GMIR.Fixed
import GMIR.Flagged
def GMIR.checkedRules := GMIR.catalog ++ GMIR.integers ++ GMIR.tuples ++
  GMIR.fixedCasts ++ GMIR.fixedSelects ++ GMIR.flagless
