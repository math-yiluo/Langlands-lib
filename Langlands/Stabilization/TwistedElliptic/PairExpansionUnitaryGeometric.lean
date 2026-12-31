import Langlands.Stabilization.TwistedElliptic.PairExpansionUnitaryExample
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormSL

/-! # A rational elliptic orbit containing no special point -/

noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GroupScheme.GaloisPointComparison Endoscopy Centralizer
open SpecialPrenormRealization (model coord)

local notation "K" => AlgebraicClosure ℚ
local notation "Mat" => Matrix (Fin 4) (Fin 4) K

/-- The geometric orbit of the rational elliptic identity misses every special point,
even without asking for a specified descent cochain on that point. -/
def PairExpansionUnitaryGeometricStatement : Prop :=
    ∃ (G : GroupScheme (Spec (CommRingCat.of ℚ))) (hG : IsConnectedReductive G)
      (θ : G ≅ G) (L : QuasiSplitChart ℚ) (D : TwistedInnerForm θ L)
      (e : overClosure G ≅ model K) (ρ : Geom G →* Mat),
      let B : Mat := diagonal ![1, 1, 1, -1]
      IsQuasiSemisimple θ 1 ∧ SplitRegular θ ∧ IsElliptic hG θ 1 ∧
      Subsingleton (positiveTwistedCentre θ) ∧ (∀ q, D.IsSpecialPoint q →
        ∀ x, D.translate x (geometricPoint 1) ≠ q) ∧
      (∀ t, ρ t = coord (rationalPoints.map e.hom ((geomEquiv G).symm t))) ∧
      Function.Injective ρ ∧ (∀ t, (ρ t).det = 1) ∧ (∀ X : Mat, X.det = 1 → ∃ t, ρ t = X) ∧
      (∀ t, ρ (geomAut θ t) * B * (ρ t)ᵀ = B) ∧
      (∀ t, t ∈ geomFull hG θ 1 ↔ ρ t * B * (ρ t)ᵀ = B)

end Langlands.Stabilization.TwistedElliptic
