import Langlands.Stabilization.TwistedElliptic.SpecialPrenormNorm

/-! # A real twisted inner form with orthogonal centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Centralizer

/-- Realization of the degree-four unitary data on actual group schemes,
with the rational point equal to the identity. -/
def SpecialPrenormRealizationStatement : Prop :=
  ∃ (G : GroupScheme (Spec (CommRingCat.of ℝ))) (hG : IsConnectedReductive G)
    (θ : G ≅ G) (L : QuasiSplitChart ℝ) (D : TwistedInnerForm θ L)
    (σ : Gal ℝ) (ρ : Geom G →* Matrix (Fin 4) (Fin 4) (AlgebraicClosure ℝ))
    (a : AlgebraicClosure ℝ),
    let P := diagonal ![(1 : AlgebraicClosure ℝ), 1, 1, -1]
    IsQuasiSemisimple θ 1 ∧ σ * σ = 1 ∧ a ^ 4 = -1 ∧ σ a * a = 1 ∧
    Function.Injective ρ ∧ (∀ t, (ρ t).det = 1) ∧
    (∀ X : Matrix (Fin 4) (Fin 4) (AlgebraicClosure ℝ), X.det = 1 → ∃ t, ρ t = X) ∧
    (∀ t, ρ (σ • t) * P * ((ρ t).map σ)ᵀ = P) ∧
    ρ ((geomIso D.groupIso).symm (D.u σ)) =
      !![0, 0, 0, -a; 0, 0, a, 0; 0, -a, 0, 0; -a, 0, 0, 0] ∧
    ∀ t, t ∈ geomFull hG θ 1 ↔ ρ t * P * (ρ t)ᵀ = P

end Langlands.Stabilization.TwistedElliptic
