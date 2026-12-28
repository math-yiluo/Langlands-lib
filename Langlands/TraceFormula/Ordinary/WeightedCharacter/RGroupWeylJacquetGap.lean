import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakCasselmanCoefficient
import Langlands.Representation.Jacquet.IwahoriContractionAdmissibility
import Langlands.Representation.Jacquet.Normalized
import Langlands.Representation.Exponents.Central

/-! # Compact compression away from the unitary Jacquet branches -/

noncomputable section

open Langlands.Jacquet Langlands.HarishChandraSchwartz
open scoped NNReal

universe u v w r

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

/-- A cyclic weak length bound and distinct unitary branch eigenvalues
transfer the bound on nonunitary central values to the joint kernel of
the branch evaluations on compact fixed vectors. -/
def WeylJacquetGapStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    (N M Nbar : Subgroup G) [WeaklyLocallyCompactSpace M] (hMN : M ≤ Subgroup.normalizer N)
    (δ : M →* ℝ≥0ˣ) (z : Subgroup.center M)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)),
    IsIwahoriContraction K N M Nbar ((z : M) : G) →
    ∀ (E : Type v) [AddCommGroup E] [Module ℂ E] (π : Representation ℂ G E) (hπ : IsSmooth π),
    let σ := normalizedActionOfModulus π N M hMN δ
    let j := zpowersHom M (z : M)
    let hj : ∀ n, j n ∈ Subgroup.center M := fun n => (Subgroup.center M).zpow_mem z.property n.toAdd
    let T := (inverseHalfCharacter δ (z : M) : ℂ) • compressedAction π hπ K hK ((z : M) : G)
    IsAdmissible σ →
    ∀ (ι : Type w) [Fintype ι] (Y : ι → Type r) [∀ i, AddCommGroup (Y i)]
      [∀ i, Module ℂ (Y i)] (τ : ∀ i, Representation ℂ M (Y i)) (μ : ι → ℂˣ)
      (f : ∀ i, σ.IntertwiningMap (τ i)) (ρ : ℝ),
    (∀ i, (τ i).IsIrreducible) → (∀ i, f i ≠ 0) → Function.Injective μ →
    (∀ i, ‖(μ i : ℂ)‖ = 1) → (∀ i y, τ i (z : M) y = (μ i : ℂ) • y) →
    Module.length (MonoidAlgebra ℂ M) (unitaryWeightPart j hj σ).toRepresentation.asModule ≤
      Fintype.card ι →
    0 ≤ ρ → ρ < 1 → (∀ χ : Subgroup.center M →* ℂˣ, IsCentralExponent σ χ →
      ‖(χ z : ℂ)‖ ≠ 1 → ‖(χ z : ℂ)‖ ≤ ρ) →
    let F := fun i (x : fixedVectors π K.toSubgroup) => f i (Jacquet.mk π N (x : E))
    (∀ i x, F i (T x) = (μ i : ℂ) • F i x) ∧
    ∀ eigen : ℂ, ∀ x : fixedVectors π K.toSubgroup, (∀ i, F i x = 0) → x ≠ 0 →
      T x = eigen • x → ‖eigen‖ ≤ ρ

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
