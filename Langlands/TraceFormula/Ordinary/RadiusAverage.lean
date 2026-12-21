import Langlands.TraceFormula.Ordinary.CentralProjection
import Langlands.Analysis.CompactWeightedIntegral
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.UniformSpace.Ascoli

/-! # Unconditional sums of distributions under central projection -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Langlands.QuotientIntegration Bornology
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.CentralProjection

variable {Z : Type*} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  (Γ : Subgroup Z) {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  (f : Z → E) (hf : Continuous f)

/-- A continuous test orbit evaluated by a distribution invariant under the
rational subgroup on this orbit. -/
def orbit (A : E →L[ℝ] ℂ) (hA : ∀ γ : Γ, ∀ z, A (f (γ.val * z)) = A (f z)) :
    C(LeftQuotient Γ, ℂ) where
  toFun := descend Γ (fun z => A (f z)) hA
  continuous_toFun := (leftQuotient_isOpenQuotientMap Γ).isQuotientMap.continuous_iff.mpr
    (A.continuous.comp hf)

theorem orbit_apply (A : E →L[ℝ] ℂ) (hA : ∀ γ : Γ, ∀ z, A (f (γ.val * z)) = A (f z))
    (q : LeftQuotient Γ) : orbit Γ f hf A hA q = A (f q.out) := by
  change orbit Γ f hf A hA q = orbit Γ f hf A hA (Quotient.mk _ q.out)
  rw [Quotient.out_eq]

variable {ι : Type*} (B : ι → E →L[ℝ] ℂ) (A : E →L[ℝ] ℂ)
  (h : ∀ x, HasSum (fun i => B i x) (A x))
  (hB : ∀ i, ∀ γ : Γ, ∀ z, B i (f (γ.val * z)) = B i (f z))

omit [TopologicalSpace Z] [IsTopologicalGroup Z] in
include h hB in
theorem invariant_sum (γ : Γ) (z : Z) : A (f (γ.val * z)) = A (f z) := by
  have he := h (f (γ.val * z))
  simp only [hB] at he
  exact he.unique (h (f z))

variable [IsUniformAddGroup E] [ContinuousSMul ℝ E] [BarrelledSpace ℝ E]
  [CompactSpace (LeftQuotient Γ)]

/-- The finite partial sums converge in the uniform topology on the quotient.
There is no countability hypothesis on the index. -/
theorem hasSum_orbit :
    HasSum (fun i => orbit Γ f hf (B i) (hB i))
      (orbit Γ f hf A (invariant_sum Γ f B A h hB)) := by
  let p (s : Finset ι) : E →L[ℝ] ℂ := ∑ i ∈ s, B i
  have hp (s : Finset ι) (x : E) : p s x = ∑ i ∈ s, B i x := by simp [p]
  have hbound (x : E) : IsVonNBounded ℝ (Set.range fun s : Finset ι => p s x) := by
    apply NormedSpace.isVonNBounded_of_isBounded
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨∑' i, ‖B i x‖, ?_⟩
    rintro _ ⟨s, rfl⟩
    change ‖p s x‖ ≤ _
    rw [hp]
    exact (norm_sum_le _ _).trans ((h x).summable.norm.sum_le_tsum s (fun _ _ => norm_nonneg _))
  have he : Equicontinuous (fun s x => p s x) :=
    (PolynormableSpace.banach_steinhaus (𝓕 := p) hbound).equicontinuous
  let q (s : Finset ι) : C(LeftQuotient Γ, ℂ) := ∑ i ∈ s, orbit Γ f hf (B i) (hB i)
  let a := orbit Γ f hf A (invariant_sum Γ f B A h hB)
  have hq (s : Finset ι) (z : Z) : q s (leftQuotientMap Γ z) = p s (f z) := by
    rw [hp]
    simp only [q, ContinuousMap.sum_apply]
    rfl
  have heq : Equicontinuous (fun s x => q s x) := by
    rw [equicontinuous_iff_continuous] at he ⊢
    apply (leftQuotient_isOpenQuotientMap Γ).isQuotientMap.continuous_iff.mpr
    change Continuous (fun z => UniformFun.ofFun (fun s => q s (leftQuotientMap Γ z)))
    simp only [hq]
    exact he.comp hf
  have ht : Tendsto (fun s x => q s x) atTop (𝓝 (fun x => a x)) := by
    rw [tendsto_pi_nhds]
    intro x
    induction x using Quotient.inductionOn with
    | _ z =>
      change Tendsto (fun s => q s (leftQuotientMap Γ z)) atTop (𝓝 (A (f z)))
      simp only [hq, hp]
      exact h (f z)
  change Tendsto q atTop (𝓝 a)
  rw [ContinuousMap.tendsto_iff_tendstoUniformly]
  exact UniformFun.tendsto_iff_tendstoUniformly.mp
    ((heq.tendsto_uniformFun_iff_pi _ _).mpr ht)

variable [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
  (ν : Measure (LeftQuotient Γ)) [IsFiniteMeasure ν] (ζ : Z →* Circle)

include hf h hB in
/-- Central averaging preserves the sum of the radius distributions. -/
theorem hasSum_average (cζ : Continuous ζ) (hζ : ∀ γ : Γ, ζ γ = 1) :
    HasSum (fun i => average Γ ν ζ (fun z => B i (f z)))
      (average Γ ν ζ (fun z => A (f z))) := by
  let w : C(LeftQuotient Γ, ℂ) := ⟨_, continuous_out Γ ζ cζ hζ⟩
  have hs := (Langlands.Analysis.compactWeightedIntegral ν w).hasSum
    (hasSum_orbit Γ f hf B A h hB)
  simpa only [Langlands.Analysis.compactWeightedIntegral_apply, orbit_apply, smul_eq_mul,
    w, ContinuousMap.coe_mk, average] using hs

end Langlands.TraceFormula.Ordinary.CentralProjection
