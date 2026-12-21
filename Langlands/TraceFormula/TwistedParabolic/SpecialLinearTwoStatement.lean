import Langlands.TraceFormula.TwistedParabolic.SingleRoot
import Langlands.GroupScheme.Reductive.SpecialLinear
import Langlands.GroupScheme.Reductive.SpecialLinearRoots
import Langlands.GroupScheme.Rational.GeneralLinearIndexing

/-! # Twisted standard parabolics, signs and cutoffs on split SL₂ -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme GroupScheme.RealTorusSpace

/-- Split `SL₂` with the diagonal torus `t ↦ diag(t, t⁻¹)` and the cocharacter of weight one:
the torus is maximal split, the cocharacter is generic, and the single simple root table holds
for the root of the upper right entry. -/
def SpecialLinearTwoStatement : Prop :=
  ∀ (F : Type u) [Field F],
    ∃ hi : IsMaximalSplitTorus (SpecialLinear.FinSucc.diagonalTorus 1 (CommRingCat.of F)),
      IsGenericCocharacter (SpecialLinear.FinSucc.diagonalTorus 1 (CommRingCat.of F))
        (GeneralLinear.cocharacterOfWeights F (fun _ : Fin 1 => (1 : ℤ))) ∧
      SingleRootTable (SpecialLinear.isConnectedReductive F (Fin 2) 0) hi
        (GeneralLinear.cocharacterOfWeights F (fun _ : Fin 1 => (1 : ℤ)))
        (SpecialLinear.FinSucc.rootChar 1 F 0 1)

end Langlands.TraceFormula.TwistedParabolic
