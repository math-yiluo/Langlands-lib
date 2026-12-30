import Langlands.GroupScheme.Examples.HermitianMatrixGroupSplitting
import Langlands.Stabilization.TwistedElliptic.InnerForm

/-! # Geometric matrix coordinates for the special unitary group -/

noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GroupScheme.SU3Root GroupScheme.HermitianMatrix

universe u

/-- A splitting over the algebraic closure compatible with both possible
restrictions of the Galois action on the quadratic coefficient field. -/
def PairExpansionUnitarySplittingStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    (j : E →ₐ[F] AlgebraicClosure F) (H : Form (fieldInvolution F E) (Fin 4)),
    let G := GroupModel.groupScheme F E H
    let C := CommRingCat.of (AlgebraicClosure F)
    let B := ((H.gram⁻¹ : GeneralLinearGroup (Fin 4) E) : Matrix (Fin 4) (Fin 4) E).map j
    IsConnectedReductive G ∧
    ∃ (e : overClosure G ≅ SpecialLinear.groupScheme (Fin 4) C)
      (ρ : Geom G →* Matrix (Fin 4) (Fin 4) (AlgebraicClosure F)),
      (∀ t, ρ t = (SpecialLinear.pointsEquiv (Fin 4) C (Over.mk (𝟙 (Spec C)))
        (rationalPoints.map e.hom ((geomEquiv G).symm t))).val.map (Scheme.ΓSpecIso C).hom) ∧
      Function.Injective ρ ∧ (∀ t, (ρ t).det = 1) ∧
      (∀ X : Matrix (Fin 4) (Fin 4) (AlgebraicClosure F), X.det = 1 → ∃ t, ρ t = X) ∧
      ∀ σ : Gal F,
        ((∀ x, σ (j x) = j x) → ∀ t, ρ (σ • t) = (ρ t).map σ) ∧
        ((∀ x, σ (j x) = j (conjugation F E x)) →
          ∀ t, ρ (σ • t) * B * ((ρ t).map σ)ᵀ = B)

end Langlands.Stabilization.TwistedElliptic
