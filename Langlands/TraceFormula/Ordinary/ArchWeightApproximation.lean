import Langlands.Representation.Archimedean.CompactRepresentativeWeightDensity
import Langlands.Representation.Archimedean.CompactSmoothApproximation
import Langlands.Analysis.CompactSubgroupAverageDuality
import Mathlib.Topology.Sets.Opens

/-! # Simultaneous compact-open approximation by finite translation weights -/

noncomputable section

open MeasureTheory TopologicalSpace Topology Function Filter Set
open Langlands.CompactRepresentativeWeights

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary.Arch

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsFiniteMeasure ν]
    {Y : Type*} [TopologicalSpace Y] {ι : Type*}

omit [T2Space K] in
private theorem continuous_integral_compact {f : Y → K → ℂ}
    (h : Continuous (uncurry f)) : Continuous fun y => ∫ k, f y k ∂ν := by
  let g : C(Y × K, ℂ) := ⟨uncurry f, h⟩
  have hI : Continuous fun u : Lp ℂ 1 ν => ∫ k, u k ∂ν := continuous_integral
  refine (hI.comp ((ContinuousMap.toLp (E := ℂ) 1 ν ℂ).continuous.comp
    g.curry.continuous)).congr ?_
  intro y
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) ν (g.curry y))

/-- Average a continuous family over its compact parameter space. -/
def kernelAverage (F : C(K × Y, ℂ)) (a : C(K, ℂ)) : C(Y, ℂ) where
  toFun y := ∫ k, a k * F (k, y) ∂ν
  continuous_toFun := by
    have hc : Continuous (uncurry fun (y : Y) (k : K) => a k * F (k, y)) :=
      (a.continuous.comp continuous_snd).mul (F.continuous.comp continuous_swap)
    exact continuous_integral_compact ν hc

omit [T2Space K] in
theorem continuous_kernelAverage (F : C(K × Y, ℂ)) : Continuous (kernelAverage ν F) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hc : Continuous (uncurry fun (p : C(K, ℂ) × Y) (k : K) => p.1 k * F (k, p.2)) :=
    (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
      (F.continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  exact continuous_integral_compact ν hc

omit [T2Space K] in
private theorem kernelAverage_norm_sub_le (F : C(K × Y, ℂ)) (a : C(K, ℂ))
    (ha : (∫ k, a k ∂ν) = 1) (ha' : (∫ k, ‖a k‖ ∂ν) = 1)
    (x : K) (y : Y) (ε : ℝ) (h : ∀ k, a k ≠ 0 → ‖F (k, y) - F (x, y)‖ ≤ ε) :
    ‖kernelAverage ν F a y - F (x, y)‖ ≤ ε := by
  have hi : Integrable (fun k => a k * F (k, y)) ν :=
    (a.continuous.mul (F.continuous.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj := a.continuous.integrable_of_hasCompactSupport (μ := ν)
    (HasCompactSupport.of_compactSpace _)
  have he : (∫ k, a k * F (x, y) ∂ν) = F (x, y) := by
    rw [integral_mul_const, ha, one_mul]
  change ‖(∫ k, a k * F (k, y) ∂ν) - F (x, y)‖ ≤ ε
  rw [← he, ← integral_sub hi (hj.mul_const _)]
  apply le_trans (norm_integral_le_of_norm_le (hj.norm.mul_const ε) ?_)
  · rw [integral_mul_const, ha', one_mul]
  filter_upwards with k
  rw [← mul_sub, norm_mul]
  by_cases hk : a k = 0
  · simp only [hk, norm_zero, zero_mul, le_refl]
  exact mul_le_mul_of_nonneg_left (h k hk) (norm_nonneg _)

omit [T2Space K] in
private theorem tendsto_kernelAverage (F : C(K × Y, ℂ)) (x : K)
    (a : OpenNhdsOf x → C(K, ℂ))
    (hs : ∀ U k, a U k ≠ 0 → k ∈ U)
    (ha : ∀ U, (∫ k, a U k ∂ν) = 1)
    (ha' : ∀ U, (∫ k, ‖a U k‖ ∂ν) = 1) :
    Tendsto (fun U => kernelAverage ν F (a U)) atBot (𝓝 (F.curry x)) := by
  rw [ContinuousMap.tendsto_compactOpen_iff_forall]
  intro L hL
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have hc : Continuous fun k => (F.curry k).restrict L :=
    (ContinuousMap.continuous_restrict L).comp F.curry.continuous
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ := half_pos hε
  obtain ⟨V, -, hV⟩ := (OpenNhdsOf.basis_nhds (x := x)).mem_iff.mp
    (hc.continuousAt (x := x) (Metric.ball_mem_nhds _ hδ))
  filter_upwards [eventually_le_atBot V] with U hU
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ hδ.le).mpr ?_) (half_lt_self hε)
  intro y
  refine kernelAverage_norm_sub_le ν F (a U) (ha U) (ha' U) x y (ε / 2) ?_
  intro k hk
  have hdist : dist ((F.curry k).restrict L) ((F.curry x).restrict L) < ε / 2 :=
    hV (hU (hs U k hk))
  rw [dist_eq_norm] at hdist
  exact (((F.curry k).restrict L - (F.curry x).restrict L).norm_coe_le_norm y).trans hdist.le

theorem mem_closure_kernelAverage [ν.IsOpenPosMeasure] (F : ι → C(K × Y, ℂ)) (x : K)
    {S : Set C(K, ℂ)} (hS : Dense S) :
    (fun i => (F i).curry x) ∈ closure ((fun a i => kernelAverage ν (F i) a) '' S) := by
  choose a hs ha ha' using fun U : OpenNhdsOf x =>
    Langlands.Archimedean.CompactSmoothAverage.exists_normalized_weight ν x
      (U.isOpen.mem_nhds U.mem')
  have ht : Tendsto (fun U i => kernelAverage ν (F i) (a U)) atBot
      (𝓝 (fun i => (F i).curry x)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_kernelAverage ν (F i) x a hs ha ha'
  have hc : Continuous fun a i => kernelAverage ν (F i) a :=
    continuous_pi fun i => continuous_kernelAverage ν (F i)
  exact isClosed_closure.mem_of_tendsto ht (Eventually.of_forall fun U =>
    image_closure_subset_closure_image hc ⟨a U, hS (a U), rfl⟩)

section Group

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

/-- One weight suffices for every finite set of compact-open constraints, even when
the family itself is indexed by arbitrarily many derivative words. -/
theorem mem_closure_finite_kernelAverage (F : ι → C(H × Y, ℂ)) :
    (fun i => (F i).curry 1) ∈ closure ((fun a i => kernelAverage μ (F i) a) ''
      (finiteWeights (K := H) : Set C(H, ℂ))) :=
  mem_closure_kernelAverage μ F 1 (Langlands.Archimedean.dense_finiteWeights_of_compactGroup μ)

end Group

end Langlands.TraceFormula.Ordinary.Arch
