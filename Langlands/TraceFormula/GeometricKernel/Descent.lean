import Langlands.TraceFormula.GeometricKernel.Basic
import Langlands.Endoscopy.Truncation.KernelFiniteness
import Langlands.Global.RepresentedAdelicSubgroupQuotient

/-! # Descent and continuity of the class-restricted parabolic kernel -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel

open Global GroupScheme Endoscopy.Truncation

/-- Descent through the rational radical and invariance of the integrated
kernel. A pair of parabolic translations is allowed whenever it preserves
the mask `s`. Simultaneous translation suffices for the diagonal. -/
def ParabolicDescentStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G U : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine U.X.left]
    (j : U ⟶ G) [IsClosedImmersion j.hom.hom.left],
    IsConnectedReductive G → Smooth U.X.hom → ConnectedSpace U.X.left → IsUnipotent U →
    let A := AdelicGroupPoints F G
    let V := SubgroupFunctor.range j
    let N := AdelicSubgroupPoints.adelicPoints F G V
    let Λ := AdelicSubgroupPoints.rationalSubgroup F G V
    haveI : IsClosed (N : Set A) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
    let dq := AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G V
    let Γ := AdelicGroupPoints.rationalSubgroup F G
    let Z := RestrictionSplitCentre.canonicalSubgroup F G
    ∀ (P : Subgroup A) (θ : A ≃ₜ* A) (ω : A →* Circle) (f₁ : A → ℂ) (s : Set A),
    P ≤ Γ → (∀ r : Λ, r.val.val ∈ P) →
    (∀ t ∈ P, ∀ n ∈ N, t * n * t⁻¹ ∈ N) →
    (∀ t ∈ P, ∀ r : Λ, ∃ r' : Λ, r'.val.val = t * r.val.val * t⁻¹) →
    (∀ p ∈ P, θ p ∈ P) → (∀ z ∈ Z, θ z ∈ Z) →
    Continuous ω → (∀ g ∈ Γ, ω g = 1) → (∀ z ∈ Z, ω z = 1) →
    KernelTest (F := F) (G := G) 1 f₁ →
    (∀ p ∈ P, ∀ r : Λ, p * θ r.val.val ∈ s ↔ p ∈ s) →
    let S := quotientSum P N Λ θ.toMulEquiv ω f₁ s
    let K := parabolicKernel P N Λ dq θ.toMulEquiv ω f₁ s
    (∀ (x y : A) (n : N),
      Summable (fun p : P => s.indicator
        (fun d => (ω y : ℂ) * f₁ (x⁻¹ * d * θ (n.val * y))) p.val) ∧
      S x y (LeftCosetSpace.mk Λ n) = rationalSum P θ.toMulEquiv ω f₁ s x y n.val) ∧
    Continuous (fun p : A × A × LeftCosetSpace Λ => S p.1 p.2.1 p.2.2) ∧
    (∀ x y : A, Integrable (S x y) dq) ∧ Continuous (Function.uncurry K) ∧
    (∀ (z w : Z) (x y : A), K (z.val * x) (w.val * y) = K x y) ∧
    ∀ t ∈ P, ∀ u ∈ P, (∀ p ∈ P, t⁻¹ * p * θ u ∈ s ↔ p ∈ s) →
      ∀ x y : A, K (t * x) (u * y) = K x y

end Langlands.TraceFormula.GeometricKernel
