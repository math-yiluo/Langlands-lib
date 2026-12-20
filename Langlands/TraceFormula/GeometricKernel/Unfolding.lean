import Langlands.TraceFormula.GeometricKernel.Basic
import Langlands.Endoscopy.Truncation.KernelFiniteness
import Langlands.Global.RepresentedAdelicSubgroupQuotient

/-! # Radical unfolding for a rational twisted Levi decomposition -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel

open Global GroupScheme Endoscopy.Truncation

/-- Analytic form of the change from the rational parabolic sum to the
rational Levi sum. The structural inputs give the rational Levi decomposition
and the action of each twisted rational Levi point on the radical lattice. -/
def RadicalUnfoldingStatement : Prop :=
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
    let dn := AdelicSubgroupPoints.normalizedHaarMeasure F G V
    ∀ (P M : Subgroup A) (θ : A ≃ₜ* A) (ω : A →* Circle) (f₁ : A → ℂ),
    P ≤ AdelicGroupPoints.rationalSubgroup F G →
    (∃ e : M × Λ ≃ P, ∀ m r, (e (m, r)).val = m.val * r.val.val) →
    (∀ m : M, ∃ a : N ≃ₜ* N, (∀ n : N, (a n).val = m.val * θ n.val * m.val⁻¹) ∧
      ∀ n, n ∈ Λ ↔ a n ∈ Λ) →
    KernelTest (F := F) (G := G) 1 f₁ →
    IsProbabilityMeasure dq ∧ dn.IsHaarMeasure ∧
    (∀ C D : Set A, IsCompact C → IsCompact D →
      ∃ (S : Finset M) (B : Set N), IsCompact B ∧
        ∀ x ∈ C, ∀ y ∈ D, ∀ (m : M) (n : N),
          f₁ (x⁻¹ * n.val⁻¹ * m.val * θ y) ≠ 0 → m ∈ S ∧ n ∈ B) ∧
    ∀ x y : A,
      (∀ n : N, quotientSum P N Λ θ.toMulEquiv ω f₁ Set.univ x y (LeftCosetSpace.mk Λ n) =
        rationalSum P θ.toMulEquiv ω f₁ Set.univ x y n.val) ∧
      Integrable (quotientSum P N Λ θ.toMulEquiv ω f₁ Set.univ x y) dq ∧
      Integrable (leviSum M N θ.toMulEquiv ω f₁ x y) dn ∧
      (∀ m : M, Integrable (fun n : N => (ω y : ℂ) * f₁ (x⁻¹ * n.val⁻¹ * m.val * θ y)) dn) ∧
      HasSum (fun m : M => ∫ n : N, (ω y : ℂ) * f₁ (x⁻¹ * n.val⁻¹ * m.val * θ y) ∂dn)
        (leviKernel M N dn θ.toMulEquiv ω f₁ x y) ∧
      parabolicKernel P N Λ dq θ.toMulEquiv ω f₁ Set.univ x y =
        leviKernel M N dn θ.toMulEquiv ω f₁ x y

end Langlands.TraceFormula.GeometricKernel
