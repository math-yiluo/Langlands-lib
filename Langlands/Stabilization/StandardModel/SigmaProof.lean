import Langlands.Stabilization.StandardModel.SigmaReduction
import Langlands.Stabilization.StandardModel.MatrixSchemeProof
import Langlands.Stabilization.StandardModel.MatrixRootSchemeProof
import Langlands.Stabilization.StandardModel.MatrixSubtorusCentralizerProof
import Langlands.Stabilization.StandardModel.MatrixWeylProof
import Langlands.LinearAlgebra.FoldingEllipticProof

/-! # Arthur's constants and the Weyl and elliptic expansions -/

namespace Langlands.Stabilization.StandardModel

/-- The finite enumerations and central quotient realizations exist, and there is a unique
supported system of constants with the quotient law and both comparison formulas. -/
theorem sigma : SigmaStatement :=
  sigmaReduction matrixScheme matrixRootScheme matrixSubtorusCentralizer matrixWeyl
    Langlands.LinearAlgebra.foldingElliptic

end Langlands.Stabilization.StandardModel
