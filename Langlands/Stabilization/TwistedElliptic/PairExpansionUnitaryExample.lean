import Langlands.Stabilization.TwistedElliptic.PairExpansionUnitary

/-! # A rational elliptic obstruction to the special prenorm condition -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Centralizer

/-- An elliptic rational identity with no special prenorm, and the consequence
for the proposed expansion under the orbital and comparison identities. -/
def PairExpansionUnitaryExampleStatement : Prop :=
  (∃ (G : GroupScheme (Spec (CommRingCat.of ℚ))) (hG : IsConnectedReductive G)
      (θ : G ≅ G) (L : QuasiSplitChart ℚ) (D : TwistedInnerForm θ L),
      IsQuasiSemisimple θ 1 ∧ SplitRegular θ ∧ IsElliptic hG θ 1 ∧
        ∀ q, ¬ D.SpecialPrenorm 1 q) ∧
    (¬ PairExpansion.EllipticPrenorms.{0}) ∧
    (HomogeneousMeasureStatement.{0} → OrbitalSignStatement.{0} → OrbitalPoissonStatement.{0} →
      SpecialMeasureStatement.{0} → SpecialComparisonStatement.{0} → ¬ PairExpansionStatement.{0})

end Langlands.Stabilization.TwistedElliptic
