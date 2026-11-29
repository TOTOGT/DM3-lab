import Mathlib
import DeuringAut
import DeuringProj
import DeuringSmooth
import DeuringEndArithmetic
import DeuringEndAdditive
import DeuringFrobenius
import DeuringTrace
import DeuringTorsion3
import DeuringTorsion7
import DeuringHecke3Arithmetic
import WeilPairingAlg
import DeuringHurwitz
import DeuringDegreeBridge
import DeuringConjugacy7
import DeuringVertexBridge7
import DeuringSpectral7
import DeuringSpectralEY7
import DeuringCardinality
import DeuringTransportGen
import DeuringSkolemNoether
import DeuringHurwitzRho
import DeuringGeomEnd
import DeuringGeomEnd2
import DeuringGeomEnd3
import DeuringHurwitzAction
import DeuringE4Link
import DeuringHurwitzE3
import EDc4
import EDc8

/-!
# DeuringIntegration.lean   (UNTESTED when written: CI is the only compiler)

Integration check: ONE module that imports every Deuring module of the merged tree together with `EDc4` (the file that
states `RPEigen`).  If it builds, all of them are mutually import-compatible in one environment (no duplicate
declarations, as happened when `Stage73e` and `StageA4o` were imported together).  It proves nothing mathematical:
`marker` is `True`.  It does NOT assert `RPEigen` or any statement of its modules.
-/

namespace DeuringIntegration

theorem marker : True := trivial

end DeuringIntegration

#print axioms DeuringIntegration.marker
