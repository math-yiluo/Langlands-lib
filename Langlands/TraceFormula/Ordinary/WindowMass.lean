import Langlands.TraceFormula.Ordinary.CompactRows
import Langlands.Automorphic.GroupSchemeQuotientL2CompactPart
import Langlands.Analysis.Local.QuotientTopology
import Langlands.Analysis.HilbertSchmidtCompactProof

/-! # Local mass and finite-dimensional spectral windows -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj CompactlySupported Pointwise InnerProductSpace
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.PositiveRealTorus

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete

section Cutoff

variable {Q : Type*} [MeasurableSpace Q] {ν : Measure Q} {S : Set Q}

theorem norm_indicator_sq (hS : MeasurableSet S) (x : Lp ℂ 2 ν) :
    ‖quotientL2Indicator hS x‖ ^ 2 = localizedMass S x := by
  rw [← integral_sq_norm_L2, localizedMass, ← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [quotientL2Indicator_ae hS x] with q hq
  by_cases h : q ∈ S <;> simp [hq, h]

private theorem integrable_sq (x : Lp ℂ 2 ν) : Integrable (fun q => ‖x q‖ ^ 2) ν :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).mp (Lp.memLp x)

/-- The unit sphere of a finite-dimensional subspace admits a single compact
cutoff retaining more than half of the mass of every vector. -/
theorem uniform_mass_of_finite [TopologicalSpace Q] [T2Space Q] [BorelSpace Q]
    (K : CompactExhaustion Q) (W : Submodule ℂ (Lp ℂ 2 ν)) [FiniteDimensional ℂ W] :
    ∃ S : Set Q, IsCompact S ∧ ∀ x ∈ W, ‖x‖ = 1 → 1 / 2 < localizedMass S x := by
  have hm (n : ℕ) := (K.isCompact n).isClosed.measurableSet
  let V := fun n : ℕ => {x : W | 1 / 2 < localizedMass (K n) x.val}
  have ho (n) : IsOpen (V n) := by
    have hc : Continuous fun x : W => localizedMass (K n) x.val := by
      simp_rw [← norm_indicator_sq (hm n)]
      exact ((quotientL2Indicator (hm n)).continuous.comp continuous_subtype_val).norm.pow 2
    exact isOpen_lt continuous_const hc
  have hc : Metric.sphere (0 : W) 1 ⊆ ⋃ n, V n := by
    intro x hx
    have hn : ‖x.val‖ = 1 := by simpa [Metric.mem_sphere] using hx
    have ht : Tendsto (fun n => localizedMass (K n) x.val) atTop (𝓝 (1 : ℝ)) := by
      have h := tendsto_setIntegral_of_monotone hm (fun _ _ h => K.subset h)
        (integrable_sq x.val).integrableOn
      rw [K.iUnion_eq, Measure.restrict_univ, integral_sq_norm_L2, hn, one_pow] at h
      exact h
    obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num))).exists
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have hd : Monotone V := by
    intro n m h x hx
    exact lt_of_lt_of_le hx (setIntegral_mono_set (integrable_sq x.val).integrableOn
      (Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall (K.subset h)))
  obtain ⟨n, hn⟩ := (isCompact_sphere (0 : W) 1).elim_directed_cover V ho hc hd.directed_le
  refine ⟨K n, K.isCompact n, fun x hx he => hn (a := (⟨x, hx⟩ : W)) ?_⟩
  simpa [Metric.mem_sphere] using he

end Cutoff

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {Y : Fin n → smoothModel F d}
  (hG : IsConnectedReductive G)

local notation "H" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "dg" => (Measure.haar : Measure H)
local notation "Γ" => canonicalRationalSubgroup F G
local notation "Q₀" => CanonicalQuotient F G
local notation "μ₀" => canonicalMeasure F G
local notation "E" => Lp ℂ 2 μ₀
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "Y₀" => normOneTangent hs hG ∘ Y

private theorem overlap_on_compact {V : Set H} (hV : IsCompact V) {S : Set Q₀}
    (hS : IsCompact S) : ∃ D : ℝ, ∀ q ∈ S,
      ∃ x : H, LeftCosetSpace.mk Γ x = q ∧ overlapMass hG V x ≤ D := by
  have hΓ := isClosed_canonicalRationalSubgroup F G centralSplitTorusCharacter hG
  let := canonicalSubgroupHaarMeasure_isHaarMeasure F G centralSplitTorusCharacter hG
  obtain ⟨W, hW, he⟩ := leftQuotient_exists_isCompact_image Γ hΓ hS
  let C := W * (V * V⁻¹) * W⁻¹
  have hc : IsCompact (Subtype.val ⁻¹' C : Set Γ) :=
    hΓ.isClosedEmbedding_subtypeVal.isCompact_preimage ((hW.mul (hV.mul hV.inv)).mul hW.inv)
  refine ⟨(canonicalSubgroupHaarMeasure F G centralSplitTorusCharacter hG).real
    (Subtype.val ⁻¹' C), fun q hq => ?_⟩
  obtain ⟨x, hx, rfl⟩ := (show q ∈ leftQuotientMap Γ '' W from he.symm ▸ hq)
  refine ⟨x, rfl, measureReal_mono (Set.preimage_mono ?_) hc.measure_lt_top.ne⟩
  rintro _ ⟨a, ha, rfl⟩
  exact Set.mul_mem_mul (Set.mul_mem_mul hx ha) (Set.inv_mem_inv.mpr hx)

/-- Localized smoothing is Hilbert–Schmidt on the full canonical quotient. -/
theorem localized_smoothing_hilbertSchmidt (f : C_c(H, ℝ))
    (hf : Integrable f dg) (hp : ∀ a, 0 ≤ f a) (hm : ∫ a, f a ∂dg = 1)
    {S : Set Q₀} (hS : IsCompact S) (hsS : MeasurableSet S) :
    IsHilbertSchmidt ((quotientL2Indicator hsS).comp
      (canonicalL2IntegratedAction hG (fun a => (f a : ℂ)) hf.ofReal)) := by
  let : IsFiniteMeasure μ₀ := connectedReductiveQuotientFiniteVolume F G hG _ _
    (isSplitComponent_canonicalRestrictionComponent F G)
  let T := canonicalL2IntegratedAction hG (fun a => (f a : ℂ)) hf.ofReal
  obtain ⟨D, hD⟩ := overlap_on_compact hG f.hasCompactSupport hS
  let B := ‖f.toBoundedContinuousFunction‖
  have hb (a) : f a ≤ B := f.toBoundedContinuousFunction.apply_le_norm a
  obtain ⟨A, b, _⟩ := exists_hilbertBasis ℂ (E)
  refine ⟨A, b, summable_of_sum_le (c := (μ₀).real S * (B * D)) (fun _ => sq_nonneg _) ?_⟩
  intro s
  rw [← Finset.sum_attach]
  let v := fun i : s => T (b i.val)
  have hi (i : s) (_ : i ∈ Finset.univ) := (integrable_sq (v i)).integrableOn (s := S)
  simp only [ContinuousLinearMap.comp_apply, norm_indicator_sq]
  change ∑ i : s, localizedMass S (v i) ≤ _
  unfold localizedMass
  rw [← integral_finsetSum _ hi, ← smul_eq_mul, ← setIntegral_const]
  exact integral_mono_ae (integrable_finsetSum _ hi) (integrable_const _)
    (canonical_smoothing_bessel hG f hp hm B hb S hsS D hD
      (b.orthonormal.comp _ (Subtype.val_injective (p := fun i => i ∈ s))))

/-- A single compact region captures a positive fraction of the mass of every
unit eigenrow in `W` at the given finite level and spectral bound. -/
def WindowMassOn (hs : SmoothOfRelativeDimension d G.X.hom) (Y : Fin n → smoothModel F d)
    (U : OpenSubgroup Hf) (W : Submodule ℂ E) (L : ℝ) : Prop :=
  ∃ S : Set Q₀, IsCompact S ∧ ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, ‖s‖ ≤ L → ∀ y ∈ W,
    y ∈ discreteEigenblock hs (normOneTangent hs hG ∘ Y) π₀ U s →
    ‖y‖ = 1 → c ^ 2 ≤ localizedMass S y

variable {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
  {W : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))} {L : ℝ}

theorem windowMassOn_of_finite (h : FiniteDimensional ℂ (boundedRowsOn hs Y₀ π₀ U W L)) :
    WindowMassOn hG hs Y U W L := by
  let : T2Space Q₀ := canonicalQuotient_t2Space F G centralSplitTorusCharacter hG
  let : BorelSpace Q₀ := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  let K := LeftCosetSpace.compactExhaustionImage Γ (CompactExhaustion.choice H)
  obtain ⟨S, hS, hm⟩ := uniform_mass_of_finite K (boundedRowsOn hs Y₀ π₀ U W L)
  refine ⟨S, hS, 1 / 2, by norm_num, fun s hsL y hy he hn => ?_⟩
  have hw : y ∈ boundedRowsOn hs Y₀ π₀ U W L :=
    (le_iSup (fun s : {s : ℂ // ‖s‖ ≤ L} => W ⊓ discreteEigenblock hs Y₀ π₀ U s.val)
      ⟨s, hsL⟩) (show y ∈ W ⊓ discreteEigenblock hs Y₀ π₀ U s from ⟨hy, he⟩)
  exact le_trans (by norm_num : ((1 : ℝ) / 2) ^ 2 ≤ 1 / 2) (hm y hw hn).le

private theorem rescale_radius {c δ : ℝ} (hc : 0 < c)
    (hd : Real.sqrt (max 1 ((Real.sqrt L / c) ^ 2)) * δ ≤ 1 / 4) :
    Real.sqrt L * δ ≤ c / 2 := by
  by_cases h : 0 ≤ δ
  · have hle : Real.sqrt L / c ≤ Real.sqrt (max 1 ((Real.sqrt L / c) ^ 2)) :=
      (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans
        (Real.sqrt_le_sqrt (le_max_right _ _)))
    have ht := (mul_le_mul_of_nonneg_right hle h).trans hd
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at ht
    linarith
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (le_of_not_ge h)).trans
      (by positivity)

theorem boundedRowsOn_finite_of_windowMass (hU : IsCompact (U : Set Hf))
    (hk : HasFrameKernels hs Y U) (hw : WindowMassOn hG hs Y U W L) :
    FiniteDimensional ℂ (boundedRowsOn hs Y₀ π₀ U W L) := by
  let : T2Space Q₀ := canonicalQuotient_t2Space F G centralSplitTorusCharacter hG
  let : BorelSpace Q₀ := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  obtain ⟨S, hS, c, hc, hmass⟩ := hw
  obtain ⟨_, -, _, -, _, hk⟩ := hk
  obtain ⟨δ, hδ, f, hp, hm, hsupp, -, -⟩ :=
    hk (max 1 ((Real.sqrt L / c) ^ 2)) (le_max_left _ _)
  have hi : Integrable f dg := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  let T := canonicalL2IntegratedAction hG (fun a => (f a : ℂ)) hi.ofReal
  have hsS := hS.isClosed.measurableSet
  let P : E →L[ℂ] E := quotientL2Indicator hsS
  have hT : IsCompactOperator (P.comp T) :=
    hilbertSchmidtCompact E E _ (localized_smoothing_hilbertSchmidt hG f hi hp hm hS hsS)
  have hP (x : E) : ‖P x‖ ≤ ‖x‖ := by
    have h : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := (norm_indicator_sq hsS x).trans_le (localizedMass_le S x)
    exact le_of_sq_le_sq h (norm_nonneg _)
  have ha : AgreesOnNormOne hG π₀ := fun _ _ _ => rfl
  apply boundedRowsOn_finite (norm_canonicalL2RightAction hG)
  intro A e he hW heig
  refine finite_of_isCompactOperator_orthonormal hT he (half_pos hc) fun i => ?_
  obtain ⟨s, hsL, hrow⟩ := heig i
  have hlo : c ≤ ‖P (e i)‖ := le_of_sq_le_sq
    ((hmass s hsL _ (hW i) hrow (he.1 i)).trans_eq (norm_indicator_sq hsS _).symm)
    (norm_nonneg _)
  have hclose : ‖T (e i) - e i‖ ≤ c / 2 :=
    (ha.average_le (norm_canonicalL2RightAction hG) hU (he.1 i) hsL hrow f hi hp hm hsupp).trans
      (rescale_radius hc hδ)
  have hdiff := (hP _).trans hclose
  rw [map_sub] at hdiff
  change c / 2 ≤ ‖P (T (e i))‖
  linarith [norm_sub_norm_le (P (e i)) (P (T (e i))), norm_sub_rev (P (e i)) (P (T (e i)))]

theorem mainTerm.finiteResidualRows_iff_windowMass
    (hY : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v;
      Submodule.span ℝ (Set.range Y) = ⊤) :
    mainTerm.FiniteResidualRows hG hs Y ↔
      ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) → ∀ L : ℝ, 1 ≤ L →
        WindowMassOn hG hs Y U
          (canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter parabolicDynamic hG)ᗮ L :=
  ⟨fun h U hU L hL => windowMassOn_of_finite hG (h U hU L hL),
    fun h U hU L hL => boundedRowsOn_finite_of_windowMass hG hU
      (hasFrameKernels_of_span hs hY hU) (h U hU L hL)⟩

end Langlands.TraceFormula.Ordinary
