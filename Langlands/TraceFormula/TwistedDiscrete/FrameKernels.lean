import Langlands.TraceFormula.TwistedDiscrete.PolynomialCount
import Langlands.TraceFormula.TwistedDiscrete.FrameBox
import Langlands.Global.AdelicGardingApproximationProof

/-! # Polynomial probability kernels and discrete spectra at compact levels -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Set Metric
open scoped CategoryTheory.MonObj CompactlySupported Manifold ContDiff ENNReal NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicGardingApproximation
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

/-- Normalize a continuous cutoff on a relatively compact neighborhood,
controlling its supremum by the reciprocal mass of the compact core. -/
theorem exists_probability_cutoff {Q : Type*} [TopologicalSpace Q] [T2Space Q]
    [LocallyCompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    (ν : Measure Q) [IsFiniteMeasureOnCompacts ν] {K V : Set Q}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) {b : ℝ} (hb : 0 < b)
    (hν : b ≤ ν.real K) : ∃ f : C_c(Q, ℝ), (∀ x, 0 ≤ f x) ∧ (∫ x, f x ∂ν = 1) ∧
      tsupport f ⊆ V ∧ ∀ x, f x ≤ b⁻¹ := by
  obtain ⟨u, hu, hcu, hsu, hub⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hKV
  have hi : Integrable u ν := u.continuous.integrable_of_hasCompactSupport hcu
  let a := ∫ x, u x ∂ν
  have ha : b ≤ a := by
    calc
      b ≤ ν.real K := hν
      _ = ∫ _x in K, (1 : ℝ) ∂ν := by simp
      _ = ∫ x in K, u x ∂ν := setIntegral_congr_fun hK.measurableSet hu.symm
      _ ≤ a := setIntegral_le_integral hi (Eventually.of_forall fun x => (hub x).1)
  have ha₀ := hb.trans_le ha
  let f : C_c(Q, ℝ) := ⟨⟨fun x => a⁻¹ * u x, continuous_const.mul u.continuous⟩,
    (show HasCompactSupport u from hcu).comp_left (g := fun x : ℝ => a⁻¹ * x) (mul_zero _)⟩
  refine ⟨f, fun x => mul_nonneg (inv_nonneg.mpr ha₀.le) (hub x).1, ?_, ?_, fun x => ?_⟩
  · change ∫ x, a⁻¹ * u x ∂ν = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ ha₀.ne'
  · exact (tsupport_smul_subset_right (fun _ : Q => a⁻¹) u).trans hsu
  · exact (mul_le_of_le_one_right (inv_nonneg.mpr ha₀.le) (hub x).2).trans
      (inv_anti₀ hb ha)

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  {hG : IsConnectedReductive G}
local notation "H" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "dg" => (Measure.haar : Measure H)
local notation "dm" => (Measure.haar : Measure M)
local notation "I∞" => 𝓘(ℝ, smoothModel F d)

/-- A subset of the infinite points together with a fixed open finite level. -/
def levelBox (U : OpenSubgroup Hf) (S : Set M) : Set H :=
  (split F G) ⁻¹' (S ×ˢ (U : Set Hf))

variable {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}

omit [LocallyOfFiniteType G.X.hom] in
theorem levelBox_compact (hU : IsCompact (U : Set Hf)) {S : Set M} (hS : IsCompact S) :
    IsCompact (levelBox U S) :=
  (split F G).toHomeomorph.isCompact_preimage.mpr (hS.prod hU)

omit [LocallyOfFiniteType G.X.hom] in
theorem levelBox_open (U : OpenSubgroup Hf) {S : Set M} (hS : IsOpen S) :
    IsOpen (levelBox U S) := (hS.prod U.isOpen).preimage (split F G).continuous

omit [LocallyOfFiniteType G.X.hom] in
theorem levelBox_mono (U : OpenSubgroup Hf) {S T : Set M} (h : S ⊆ T) :
    levelBox U S ⊆ levelBox U T := Set.preimage_mono (Set.prod_mono_left h)

theorem levelBox_mass (hU : IsCompact (U : Set Hf)) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : Set M, IsCompact S → (dg).real (levelBox U S) = c * (dm).real S := by
  let : MeasurableSpace Hf := borel Hf
  let : BorelSpace Hf := ⟨rfl⟩
  let db : Measure Hf := Measure.haar
  let k := splitHaarFactor (split F G) dg dm db
  have hk : 0 < (k : ℝ) := splitHaarFactor_pos _ _ _ _
  have hb : 0 < db.real (U : Set Hf) := ENNReal.toReal_pos
    (U.isOpen.measure_pos db ⟨1, U.one_mem⟩).ne' hU.measure_lt_top.ne
  refine ⟨k * db.real (U : Set Hf), mul_pos hk hb, fun S hS => ?_⟩
  have he : (dg).real (levelBox U S) = ((dg).map (split F G)).real (S ×ˢ (U : Set Hf)) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply (f := ⇑(split F G)) (split F G).continuous.measurable
      (hS.prod hU).measurableSet]
    rfl
  rw [he, map_eq_splitHaarFactor_smul_prod _ _ dm db, measureReal_nnreal_smul_apply,
    measureReal_prod_prod]
  dsimp only [k]
  ring

omit [LocallyOfFiniteType G.X.hom] in
theorem levelBox_frameBox_subset {c : Fin n → ℝ → M} (hc : ∀ i, DirectionalFlow hs (X i) (c i))
    (U : OpenSubgroup Hf) (r : ℝ) : levelBox U (frameBox c r) ⊆ frameBall hs X U (n * r) := by
  intro g hg
  change infinite F G g ∈ frameBox c r ∧ finite F G g ∈ U at hg
  obtain ⟨t, ht, he⟩ := hg.1
  refine ⟨c, hc, (List.finRange n).map (fun i => (i, t i)), ?_, ofFinite F G (finite F G g),
    ⟨finite F G g, hg.2, rfl⟩, ?_⟩
  · rw [List.map_map]
    refine (List.sum_le_length_nsmul _ r ?_).trans_eq (by simp [nsmul_eq_mul])
    intro y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    rw [mem_closedBall, dist_zero_right] at ht
    exact (norm_le_pi_norm t i).trans ht
  · rw [List.map_map]
    change g = ofInfinite F G (frameProduct c t) * _
    rw [he, ofInfinite_eq_pair, ofFinite_eq_pair, pair_mul, mul_one, one_mul, pair_projections]

/-- Spanning at infinity suffices for the polynomial probability kernels. -/
theorem hasFrameKernels_of_span (hs : SmoothOfRelativeDimension d G.X.hom)
    (hX : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v;
      Submodule.span ℝ (Set.range X) = ⊤) (hU : IsCompact (U : Set Hf)) :
    HasFrameKernels hs X U := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  choose c hc using fun i => exists_directionalFlow hs (X i)
  have hsc : ∀ i, ContMDiff 𝓘(ℝ) I∞ ∞ (c i) := fun i => (hc i).1
  obtain ⟨ε, hε, hεn, C, hC, hbox⟩ := exists_frameBox_mass dm hsc (fun i => (hc i).2.1) X
    (fun i => (hc i).2.2.2) hX (show 0 < 1 / (4 * ((n : ℝ) + 1)) by positivity)
  obtain ⟨k, hk, hvol⟩ := levelBox_mass hU
  let m := Module.finrank ℝ (smoothModel F d)
  refine ⟨levelBox U (frameBox c ε), levelBox_compact hU (isCompact_frameBox hsc _),
    (k * C)⁻¹, by positivity, m, fun R hR => ?_⟩
  have hp := zero_lt_one.trans_le hR
  have ht := inv_pos.mpr hp
  have ht' := inv_le_one_of_one_le₀ hR
  obtain ⟨K, hK, hKs, hKm⟩ := hbox R⁻¹ ht ht'
  have hmass : k * C * (R⁻¹) ^ m ≤ (dg).real (levelBox U K) := by
    rw [hvol K hK, mul_assoc]
    exact mul_le_mul_of_nonneg_left hKm hk.le
  obtain ⟨f, hfp, hfi, hfs, hfb⟩ := exists_probability_cutoff dg (levelBox_compact hU hK)
    (levelBox_open U isOpen_interior) (levelBox_mono U hKs) (show 0 < k * C * (R⁻¹) ^ m by positivity) hmass
  refine ⟨n * (ε * R⁻¹), ?_, f, hfp, hfi, ?_, ?_, ?_⟩
  · calc
      _ ≤ R * (n * (ε * R⁻¹)) := mul_le_mul_of_nonneg_right
        (Real.sqrt_le_self_iff.mpr (Or.inr hR)) (by positivity)
      _ = n * ε := by field_simp
      _ ≤ 1/4 := by
        have h := (le_div_iff₀ (by positivity)).mp hεn
        linarith
  · exact (subset_tsupport _).trans (hfs.trans ((levelBox_mono U interior_subset).trans
      (levelBox_frameBox_subset hc U _)))
  · exact hfs.trans (levelBox_mono U (interior_subset.trans (Set.image_mono
      (closedBall_subset_closedBall (mul_le_of_le_one_right hε.le ht')))))
  · intro a
    simpa only [mul_inv_rev, inv_pow, inv_inv, mul_comm] using hfb a

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
