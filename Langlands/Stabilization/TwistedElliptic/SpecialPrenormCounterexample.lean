import Langlands.Stabilization.TwistedElliptic.SpecialPrenormSteps

/-! # Failure of universal special prenorm existence -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Centralizer

/-- A real quasi-semisimple identity with prenorms but no special prenorm,
and the resulting negations of the two universal propositions in universe zero. -/
def SpecialPrenormCounterexampleStatement : Prop :=
  (∃ (G : GroupScheme (Spec (CommRingCat.of ℝ))) (_ : IsConnectedReductive G)
      (θ : G ≅ G) (L : QuasiSplitChart ℝ) (D : TwistedInnerForm θ L),
    IsQuasiSemisimple θ 1 ∧ (∃ A : LPair D, A.IsPrenorm 1) ∧
      ∀ q : Geom L.group, ¬ D.SpecialPrenorm 1 q) ∧
  (¬ SpecialPrenormStatement.{0}) ∧ (¬ QuasiSplitSpecialPairStatement.{0})

end Langlands.Stabilization.TwistedElliptic
