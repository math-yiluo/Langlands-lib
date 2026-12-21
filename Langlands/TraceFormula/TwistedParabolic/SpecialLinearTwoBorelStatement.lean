import Langlands.GroupScheme.Rational.StandardParabolic
import Langlands.GroupScheme.Reductive.SpecialLinearTorus
import Langlands.GroupScheme.Rational.GeneralLinearIndexing

/-! # The minimal standard parabolic of split SL₂ -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme

/-- For split `SL₂` with the cocharacter of weight one, the minimal standard parabolic
consists, on every test scheme, of the points whose matrix has vanishing lower left entry. -/
def SpecialLinearTwoBorelStatement : Prop :=
  ∀ (F : Type u) [Field F] (S : Over (Spec (CommRingCat.of F)))
    (x : S ⟶ (SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)).X),
    x ∈ (standardParabolic (SpecialLinear.FinSucc.diagonalTorus 1 (CommRingCat.of F))
      (GeneralLinear.cocharacterOfWeights F (fun _ : Fin 1 => (1 : ℤ))) ∅).carrier S ↔
      (SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) S x).val 1 0 = 0

end Langlands.TraceFormula.TwistedParabolic
