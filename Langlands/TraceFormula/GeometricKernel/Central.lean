import Langlands.TraceFormula.GeometricKernel.Basic
import Langlands.Global.AdelicPrincipalQuotientProduct
import Langlands.Endoscopy.Truncation.KernelFiniteness

/-! # Averaging a geometric test over the positive split centre -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel

open Global GroupScheme Endoscopy.Truncation

/-- Integrability, continuity and support of the central average. For fixed compact
support the central integration can be restricted locally to a common compact set,
and the rational sum locally to a common finite set, before integration. -/
def CentralAverageStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G),
    let A := AdelicGroupPoints F G
    let Z := RestrictionSplitCentre.canonicalSubgroup F G
    let dz := RestrictionSplitCentre.positiveCentreHaarMeasure F G hG
    let Γ := AdelicGroupPoints.rationalSubgroup F G
    ∀ C : Set A, IsCompact C →
    (∀ D : Set A, IsCompact D → ∃ B : Set Z, IsCompact B ∧
      ∀ g ∈ D, ∀ z : Z, z.val * g ∈ C → z ∈ B) ∧
    (∀ (θ : A ≃ₜ* A) (D E : Set A), IsCompact D → IsCompact E →
      ∃ S : Finset Γ, ∀ x ∈ D, ∀ y ∈ E, ∀ (δ : Γ) (z : Z),
        z.val * (x⁻¹ * δ.val * θ y) ∈ C → δ ∈ S) ∧
    ∀ f : A → ℂ, Continuous f → Function.support f ⊆ C →
      let f₁ := centralAverage Z dz f
      (∀ g : A, Integrable (fun z : Z => f (z.val * g)) dz) ∧
      KernelTest (F := F) (G := G) 1 f₁ ∧
      (∀ g : A, f₁ g ≠ 0 → ∃ z : Z, ∃ c ∈ C, g = z.val * c) ∧
      ∀ θ : A ≃ₜ* A, FiniteKernel (F := F) (G := G) θ f₁

end Langlands.TraceFormula.GeometricKernel
