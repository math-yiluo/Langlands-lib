import Langlands.Stabilization.Ordinary.Spectral.ProjectionContinuity
import Langlands.TraceFormula.Ordinary.ProjectedTests
import Langlands.Global.AdelicRestrictedProductTest
import Langlands.Analysis.CompactManifoldVectorIntegral
import Langlands.Automorphic.GroupSchemeManifoldSmooth
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Lifting products by a normalized smooth central cutoff -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj ContDiff Manifold Pointwise Topology Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Analysis.CompactManifoldVectorIntegral

namespace Langlands.TraceFormula.Ordinary.CentralDatum

open CentralFibre
attribute [local instance] invariant finite

section CompactAverage

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  [ChartedSpace E M] [LieGroup 𝓘(ℝ, E) ∞ M]
  (K : Subgroup M) [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

private def avg (f : M → ℝ) (x : M) : ℝ := ∫ k : K, f (x * k.val) ∂Measure.haar

private theorem avg_right (f : M → ℝ) (x : M) (k : K) : avg K f (x * k.val) = avg K f x := by
  simp only [avg, mul_assoc]
  exact integral_mul_left_eq_self («μ» := Measure.haar) (fun b : K => f (x * b.val)) k

private theorem avg_support {f : M → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (avg K f) := by
  have hK : IsCompact (K : Set M) := isCompact_iff_compactSpace.mpr inferInstance
  refine HasCompactSupport.of_support_subset_isCompact (hf.isCompact.mul hK.inv) ?_
  intro x hx
  obtain ⟨k, hk⟩ := exists_ne_zero_of_integral_ne_zero
    (show (∫ k : K, f (x * k.val) ∂Measure.haar) ≠ 0 from hx)
  exact ⟨_, subset_tsupport f hk, k.val⁻¹, Set.inv_mem_inv.mpr k.property,
    mul_inv_cancel_right _ _⟩

private theorem avg_pos {f : M → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {x : M} (hx : 0 < f x) : 0 < avg K f x := by
  have hc : Continuous (fun k : K => f (x * k.val)) :=
    hf.comp (continuous_const.mul continuous_subtype_val)
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
    (fun _ => hn _) (x := 1) (by simpa using hx.ne')

private theorem avg_smooth {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x => (f x : ℂ))) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x => (avg K f x : ℂ)) := by
  let I := 𝓘(ℝ, E)
  have hs : ContMDiff (I.prod I) 𝓘(ℝ, ℂ) ∞ (fun p : M × M => (f (p.1 * p.2) : ℂ)) :=
    hf.comp (contMDiff_fst.mul contMDiff_snd)
  simpa only [ContinuousMap.one_apply, one_smul, ContinuousMap.coe_mk, integral_complex_ofReal,
    avg] using contMDiff_weightedIntegral (Measure.haar : Measure K) (1 : C(K, ℂ))
      (⟨Subtype.val, continuous_subtype_val⟩ : C(K, M)) hs

omit [IsTopologicalGroup M] in
private theorem weighted_left_smooth {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (m : Measure Y) [IsFiniteMeasureOnCompacts m]
    {S : Set Y} (hS : IsCompact S) (t : C(S, ℂ)) (j : C(S, M)) {f : M → ℂ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x => ∫ z : S, t z • f (j z * x)
      ∂(m.comap (Subtype.val : S → Y))) := by
  let I := 𝓘(ℝ, E)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let ν := m.comap (Subtype.val : S → Y)
  have : IsFiniteMeasure ν := by
    constructor
    unfold ν
    rw [Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ => MeasurableSet.subtype_image hS.isClosed.measurableSet) _ MeasurableSet.univ]
    simpa using hS.measure_lt_top («μ» := m)
  have hs : ContMDiff (I.prod I) 𝓘(ℝ, ℂ) ∞ (fun p : M × M => f (p.2 * p.1)) :=
    hf.comp (contMDiff_snd.mul contMDiff_fst)
  exact contMDiff_weightedIntegral ν t j hs

private theorem eq_near_slice {Y Z T R : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace T] (p : Y → Z → T) (hp : Continuous (Function.uncurry p))
    (x : Y) (v : Z) (D : Set T) (hx : D ∈ 𝓝 (p x v)) (f g : Y → R)
    (he : ∀ y, p y v ∈ D → f y = g y) : f =ᶠ[𝓝 x] g :=
  (show ∀ᶠ y in 𝓝 x, p y v ∈ D from
    ((Continuous.uncurry_right v hp).continuousAt (x := x)).preimage_mem_nhds hx).mono he

end CompactAverage

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (A : CentralDatum F G)

local notation "X" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "B" => FiniteAdelicGroupPoints F G
local notation "π₁" => infinite F G
local notation "π₂" => AdelicGroupPoints.finite F G
local notation "K" => A.D.K
local notation "N" => kernel A.Z

variable {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom)

/-- A smooth two-sided invariant majorant of the nonzero locus required at infinity. -/
private theorem archWeight (hd : SmoothOfRelativeDimension d G.X.hom) {C : Set M}
    (hC : IsCompact C) :
    ∃ a : M → ℝ, (fun x => (a x : ℂ)) ∈ InfinitePlotSmoothFunctions F G ∧
      Continuous a ∧ HasCompactSupport a ∧ (∀ x, 0 ≤ a x) ∧ (∀ x ∈ C, 0 < a x) ∧
      ∀ (k : K) (x : M), a (k.val * x) = a x ∧ a (x * k.val) = a x := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hd
  let := smoothIsManifold F G hd
  let := smoothLieGroup F G hd
  let : CompactSpace K := isCompact_iff_compactSpace.mp A.D.compact
  let : MeasurableSpace K := borel _
  let : BorelSpace K := ⟨rfl⟩
  obtain ⟨D, hD, hCD⟩ := exists_compact_superset hC.inv
  obtain ⟨f, hf, hs, hn⟩ := isOpen_interior.exists_contMDiff_support_eq
    (n := (⊤ : ℕ∞)) (𝓘(ℝ, smoothModel F d)) (s := interior D)
  have ht : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact hD
    (by rw [hf]; exact interior_subset)
  let g (x : M) := avg K f x⁻¹
  have hg : ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℂ) ∞ (fun x => (g x : ℂ)) :=
    (avg_smooth K (f := f) (Complex.ofRealCLM.contDiff.contMDiff.comp hs)).comp contMDiff_id.inv
  have hgc : Continuous g := Complex.continuous_re.comp hg.continuous
  have hgn (x : M) : 0 ≤ g x := integral_nonneg fun k => hn _
  have ha := avg_smooth K (f := g) hg
  refine ⟨avg K g, (isPlotSmooth_iff_contMDiff F G hd _).mpr ha,
    Complex.continuous_re.comp ha.continuous,
    avg_support K ((avg_support K ht).comp_homeomorph (Homeomorph.inv M)),
    fun _ => integral_nonneg (fun _ => hgn _), ?_, ?_⟩
  · intro x hx
    apply avg_pos K hgc hgn
    apply avg_pos K hs.continuous hn
    have h : x⁻¹ ∈ Function.support f := by rw [hf]; exact hCD (Set.inv_mem_inv.mpr hx)
    exact lt_of_le_of_ne (hn _) (Ne.symm (show f x⁻¹ ≠ 0 from h))
  · intro k x
    refine ⟨?_, avg_right K g x k⟩
    unfold avg
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    change g (k.val * x * b.val) = g (x * b.val)
    rw [mul_assoc]
    unfold g
    rw [mul_inv_rev]
    exact avg_right K f _ k⁻¹

include A in
private theorem finiteWeight {C : Set B} (hC : IsCompact C) :
    ∃ a : B → ℝ, IsLocallyConstant a ∧ HasCompactSupport a ∧
      (∀ x, 0 ≤ a x) ∧ ∀ x ∈ C, 0 < a x := by
  let U := A.D.Kf
  let D := C * (U : Set B)
  have hc : IsCompact D := hC.mul A.D.compact_finite
  have ho : IsOpen D := U.isOpen.mul_left
  let b := D.indicator (fun _ => (1 : ℝ))
  refine ⟨b, ?_, HasCompactSupport.of_support_subset_isCompact hc support_indicator_subset,
    fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) _, ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ D
    · filter_upwards [ho.mem_nhds hx] with y hy
      simp [b, hx, hy]
    · filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [b, hx, show y ∉ D from hy]
  · intro x hx
    have hm : x ∈ D := ⟨x, hx, 1, U.one_mem, mul_one x⟩
    simp [b, hm]

private def mass (w : X → ℝ) (x : X) : ℝ := ∫ z : N, w (z.val.val * x) ∂A.dz

omit [LocallyOfFiniteType G.X.hom] in
private theorem mass_mul (w : X → ℝ) (x : X) (z : N) :
    A.mass w (z.val.val * x) = A.mass w x := by
  simp only [mass, ← mul_assoc]
  exact integral_mul_right_eq_self («μ» := A.dz) (fun u : N => w (u.val.val * x)) z

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem kernel_embedding : Topology.IsClosedEmbedding (fun z : N => z.val.val) :=
  (isClosed_normOneSubgroup F G).isClosedEmbedding_subtypeVal.comp
    (A.closed.preimage (continuous_subtype_val : Continuous (Subtype.val : H → X))).isClosedEmbedding_subtypeVal

private theorem mass_continuous {w : X → ℝ} (hw : Continuous w) (ht : HasCompactSupport w) :
    Continuous (A.mass w) := by
  let : LocallyCompactSpace N :=
    (A.closed.preimage (continuous_subtype_val : Continuous (Subtype.val : H → X))).locallyCompactSpace
  let f (x : X) (z : N) := w (z.val.val * x)
  have hf : Continuous (Function.uncurry f) :=
    hw.comp ((A.kernel_embedding.continuous.comp continuous_snd).mul continuous_fst)
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨D, hD, hx⟩ := exists_compact_mem_nhds x
  let S := (fun z : N => z.val.val) ⁻¹' (tsupport w * D⁻¹)
  have hS : IsCompact S := A.kernel_embedding.isCompact_preimage (ht.isCompact.mul hD.inv)
  have hc := continuous_parametric_integral_of_continuous («μ» := A.dz) hf hS
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [hx] with y hy
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  by_contra hn
  exact hz ⟨_, subset_tsupport w hn, y⁻¹, Set.inv_mem_inv.mpr hy, mul_inv_cancel_right _ _⟩

omit [LocallyOfFiniteType G.X.hom] in
private theorem mass_eq_compact (a : M → ℝ) (b : B → ℝ) (y : M) (v : B) (D : Set X)
    (hy : pair F G y v ∈ D) (hS : MeasurableSet ((fun z : N => z.val.val) ⁻¹'
      (tsupport (fun x : X => a (π₁ x) * b (π₂ x)) * D⁻¹))) :
    let w (x : X) := a (π₁ x) * b (π₂ x)
    let S := (fun z : N => z.val.val) ⁻¹' (tsupport w * D⁻¹)
    (A.mass w (pair F G y v) : ℂ) = ∫ z : S,
      (b (π₂ z.val.val.val * v) : ℂ) • (a (π₁ z.val.val.val * y) : ℂ)
        ∂(A.dz.comap (Subtype.val : S → N)) := by
  dsimp only
  let w (x : X) := a (π₁ x) * b (π₂ x)
  let S := (fun z : N => z.val.val) ⁻¹' (tsupport w * D⁻¹)
  let ν := A.dz.comap (Subtype.val : S → N)
  let f (z : N) := (w (z.val.val * pair F G y v) : ℂ)
  have he : (∫ z : S, f z.val ∂ν) = ∫ z, f z ∂A.dz := by
    refine (integral_subtype_comap («μ» := A.dz) hS f).trans ?_
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    apply Complex.ofReal_eq_zero.mpr
    by_contra hn
    exact hz ⟨_, subset_tsupport w hn, (pair F G y v)⁻¹, Set.inv_mem_inv.mpr hy,
      mul_inv_cancel_right _ _⟩
  change (A.mass w (pair F G y v) : ℂ) = _
  unfold mass
  rw [← integral_complex_ofReal]
  change (∫ z, f z ∂A.dz) = _
  rw [← he]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [f, w, map_mul, infinite_pair, finite_pair, Complex.ofReal_mul, smul_eq_mul]
  exact mul_comm _ _

omit [LocallyOfFiniteType G.X.hom] in
include hd in
private theorem compact_mass_smooth {a : M → ℝ} {b : B → ℝ}
    (ha : (fun x => (a x : ℂ)) ∈ InfinitePlotSmoothFunctions F G) (hb : Continuous b)
    (v : B) (S : Set N) (hS : IsCompact S) :
    let := fun u : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F u
    let := smoothChartedSpace F G hd
    ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℂ) ∞ (fun y : M => ∫ z : S,
      (b (π₂ z.val.val.val * v) : ℂ) • (a (π₁ z.val.val.val * y) : ℂ)
        ∂(A.dz.comap (Subtype.val : S → N))) := by
  let := fun u : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F u
  let := smoothChartedSpace F G hd
  let := smoothIsManifold F G hd
  let := smoothLieGroup F G hd
  let I := 𝓘(ℝ, smoothModel F d)
  have hc : Continuous (fun z : S => z.val.val.val) :=
    A.kernel_embedding.continuous.comp continuous_subtype_val
  let j : C(S, M) := ⟨fun z => π₁ z.val.val.val, (π₁).continuous.comp hc⟩
  let t : C(S, ℂ) := ⟨fun z => b (π₂ z.val.val.val * v),
    Complex.continuous_ofReal.comp (hb.comp (((π₂).continuous.comp hc).mul continuous_const))⟩
  have ha' : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x : M => (a x : ℂ)) :=
    (isPlotSmooth_iff_contMDiff F G hd (fun x => (a x : ℂ))).mp ha
  exact weighted_left_smooth A.dz hS t j ha'

omit [LocallyOfFiniteType G.X.hom] in
private theorem mass_eq_near (a : M → ℝ) (b : B → ℝ) (v : B) (x : M) (D : Set X)
    (hx : D ∈ 𝓝 (pair F G x v)) (hS : MeasurableSet ((fun z : N => z.val.val) ⁻¹'
      (tsupport (fun x : X => a (π₁ x) * b (π₂ x)) * D⁻¹))) :
    let w (x : X) := a (π₁ x) * b (π₂ x)
    let S := (fun z : N => z.val.val) ⁻¹' (tsupport w * D⁻¹)
    (fun y => (A.mass w (pair F G y v) : ℂ)) =ᶠ[𝓝 x] (fun y => ∫ z : S,
      (b (π₂ z.val.val.val * v) : ℂ) • (a (π₁ z.val.val.val * y) : ℂ)
        ∂(A.dz.comap (Subtype.val : S → N))) := by
  refine eq_near_slice (pair F G) (continuous_pair F G) x v D hx _ _ ?_
  exact fun y hy => A.mass_eq_compact a b y v D hy hS

include hd in
/-- The compact integration set can be chosen uniformly on an archimedean
neighborhood. Its finite part then supplies a continuous weight. -/
private theorem mass_smooth {a : M → ℝ} {b : B → ℝ}
    (ha : (fun x => (a x : ℂ)) ∈ InfinitePlotSmoothFunctions F G) (hb : Continuous b)
    (ht : HasCompactSupport (fun x : X => a (π₁ x) * b (π₂ x))) (v : B) :
    (fun y : M => (A.mass (fun x => a (π₁ x) * b (π₂ x)) (pair F G y v) : ℂ)) ∈
      InfinitePlotSmoothFunctions F G := by
  let := fun u : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F u
  let := smoothChartedSpace F G hd
  let w (x : X) := a (π₁ x) * b (π₂ x)
  refine (isPlotSmooth_iff_contMDiff F G hd (fun y => (A.mass w (pair F G y v) : ℂ))).mpr ?_
  intro x
  obtain ⟨D, hD, hx⟩ := exists_compact_mem_nhds (pair F G x v)
  let S := (fun z : N => z.val.val) ⁻¹' (tsupport w * D⁻¹)
  have hS : IsCompact S := A.kernel_embedding.isCompact_preimage (ht.isCompact.mul hD.inv)
  exact ((A.compact_mass_smooth hd ha hb v S hS) x).congr_of_eventuallyEq
    (A.mass_eq_near a b v x D hx hS.isClosed.measurableSet)

private theorem prod_support {a : M → ℝ} {b : B → ℝ}
    (ha : HasCompactSupport a) (hb : HasCompactSupport b) :
    HasCompactSupport (fun x : X => a (π₁ x) * b (π₂ x)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((split F G).toHomeomorph.isCompact_preimage.mpr (ha.isCompact.prod hb.isCompact)) ?_
  intro x hx
  obtain ⟨hl, hr⟩ := mul_ne_zero_iff.mp (show a (π₁ x) * b (π₂ x) ≠ 0 from hx)
  exact ⟨subset_tsupport a hl, subset_tsupport b hr⟩

private theorem smooth_normalizer {C : Set X} (hC : IsCompact C) {w : X → ℝ}
    (hw : Continuous w) (ht : HasCompactSupport w) (hn : ∀ x, 0 ≤ w x)
    (hp : ∀ x ∈ C, 0 < w x) (hμ : A.dz.IsHaarMeasure) :
    ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ (∀ x : X, r (A.mass w x) ≠ 0) ∧
      ∀ x ∈ C, r (A.mass w x) = A.mass w x := by
  have hm (x : X) : 0 ≤ A.mass w x := integral_nonneg fun _ => hn _
  have hpos (x : X) (hx : x ∈ C) : 0 < A.mass w x := by
    have hc : Continuous (fun z : N => w (z.val.val * x)) :=
      hw.comp (A.kernel_embedding.continuous.mul continuous_const)
    have hs : HasCompactSupport (fun z : N => w (z.val.val * x)) :=
      (ht.comp_homeomorph (Homeomorph.mulRight x)).comp_isClosedEmbedding A.kernel_embedding
    exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hs (fun z => hn _) (x := 1)
      (by change w (1 * x) ≠ 0; rw [one_mul]; exact (hp x hx).ne')
  have hs := (hC.image (A.mass_continuous hw ht)).isClosed
  have hdj : Disjoint (A.mass w '' C) {0} := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨x, hx, he⟩
    exact (hpos x hx).ne' he
  obtain ⟨p, hps, hpr, hp0, hp1⟩ :=
    exists_contDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞)) hs isClosed_singleton hdj
  refine ⟨fun t => t + p t, contDiff_id.add hps, ?_, ?_⟩
  · intro x
    rcases (hm x).eq_or_lt with he | hl
    · dsimp only
      rw [← he, (hp1 0).mp rfl, zero_add]; exact one_ne_zero
    exact (add_pos_of_pos_of_nonneg hl (hpr (Set.mem_range_self (A.mass w x))).1).ne'
  · intro x hx
    dsimp only
    rw [(hp0 _).mp (mem_image_of_mem _ hx), add_zero]

/-- Compact support modulo the whole centre restricts to compact support modulo
its kernel, by openness of the product map to the closed height domain. -/
private theorem compact_representatives (hc : IsClosed (domain A.Z : Set X))
    {f : domain A.Z → ℂ} (hs : HasCompactSupportModulo (A.Z.subgroupOf (domain A.Z)) f) :
    ∃ C : Set X, IsCompact C ∧ ∀ x : H, f (ofNormOne A.Z x) ≠ 0 →
      ∃ z : N, z.val.val * x.val ∈ C := by
  let p := Langlands.Stabilization.Ordinary.Spectral.centralProduct A.Z A.central
  let : LocallyCompactSpace (domain A.Z) := hc.locallyCompactSpace
  let : LocallyCompactSpace A.Z := A.closed.locallyCompactSpace
  let : SigmaCompactSpace A.Z := A.closed.sigmaCompactSpace
  have hq := Langlands.Stabilization.Ordinary.Spectral.isQuotientMap_centralProduct
    A.Z A.central A.closed hc
  have ho := p.isOpenMap_of_sigmaCompact hq.surjective hq.continuous
  obtain ⟨C, hC, hsub⟩ := hs
  choose D hD hU using fun y : A.Z × H => exists_compact_mem_nhds y
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun y => p '' interior (D y))
    (fun y => ho _ isOpen_interior) (by
      intro x _
      obtain ⟨y, rfl⟩ := hq.surjective x
      exact mem_iUnion.mpr ⟨y, y, mem_interior_iff_mem_nhds.mpr (hU y), rfl⟩)
  refine ⟨(fun y : A.Z × H => y.2.val) '' (⋃ y ∈ s, D y),
    (s.isCompact_biUnion fun y _ => hD y).image (continuous_subtype_val.comp continuous_snd), ?_⟩
  intro x hx
  obtain ⟨z, hz, t, ht, he⟩ := hsub (subset_tsupport f hx)
  obtain ⟨y, hy, hty⟩ := mem_iUnion₂.mp (hs ht)
  obtain ⟨u, hu, rfl⟩ := hty
  have he' : z.val * (u.1.val * u.2.val) = x.val := congrArg Subtype.val he
  have hu' : (z.val * u.1.val)⁻¹ * x.val = u.2.val := by
    rw [← he', ← mul_assoc z.val u.1.val, inv_mul_cancel_left]
  have hk : (z.val * u.1.val)⁻¹ ∈ H := by
    have : (z.val * u.1.val)⁻¹ * x.val ∈ H := by rw [hu']; exact u.2.property
    exact ((normOneSubgroup F G).mul_mem_cancel_right x.property).mp this
  exact ⟨⟨⟨_, hk⟩, A.Z.inv_mem (A.Z.mul_mem hz u.1.property)⟩, u,
    mem_iUnion₂.mpr ⟨y, hy, interior_subset hu⟩, hu'.symm⟩

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem mass_left (w : X → ℝ) (k : X) (h : ∀ x, w (k * x) = w x) (x : X) :
    A.mass w (k * x) = A.mass w x := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change w (z.val.val * (k * x)) = w (z.val.val * x)
  have hz : z.val.val ∈ A.Z := z.property
  rw [← mul_assoc, ← Subgroup.mem_center_iff.mp (A.central hz) k, mul_assoc, h]

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem mass_right (w : X → ℝ) (k : X) (h : ∀ x, w (x * k) = w x) (x : X) :
    A.mass w (x * k) = A.mass w x := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change w (z.val.val * (x * k)) = w (z.val.val * x)
  rw [← mul_assoc, h]

private def weightedTest (f : M → ℂ) (g : B → ℂ) (a : M → ℝ) (b : B → ℝ)
    (r : ℝ → ℝ) (x : X) : ℂ :=
  f (π₁ x) * g (π₂ x) * ((a (π₁ x) * b (π₂ x) : ℝ) : ℂ) *
    (r (A.mass (fun y => a (π₁ y) * b (π₂ y)) x) : ℂ)⁻¹

include hd in
private theorem weightedTest_mem {f : M → ℂ} {g : B → ℂ} {a : M → ℝ} {b : B → ℝ}
    (hf : f ∈ InfinitePlotSmoothFunctions F G) (hg : IsLocallyConstant g)
    (W : Submodule ℂ (K → ℂ)) [hfin : FiniteDimensional ℂ W]
    (hW : ∀ x : M, (fun k : K => f (k.val⁻¹ * x)) ∈ W ∧ (fun k : K => f (x * k.val)) ∈ W)
    (ha : (fun x => (a x : ℂ)) ∈ InfinitePlotSmoothFunctions F G) (ha' : Continuous a)
    (hat : HasCompactSupport a) (hb : IsLocallyConstant b) (hbt : HasCompactSupport b)
    (hi : ∀ (k : K) (x : M), a (k.val * x) = a x ∧ a (x * k.val) = a x)
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    (hrn : ∀ x, r (A.mass (fun y => a (π₁ y) * b (π₂ y)) x) ≠ 0) :
    A.weightedTest f g a b r ∈ A.D.ordinary.space := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hd
  let := smoothIsManifold F G hd
  let := smoothLieGroup F G hd
  let w (x : X) := a (π₁ x) * b (π₂ x)
  have hw : Continuous w := (ha'.comp (π₁).continuous).mul (hb.continuous.comp (π₂).continuous)
  have ht : HasCompactSupport w := prod_support hat hbt
  let c (x : X) := (r (A.mass w x) : ℂ)⁻¹
  let q (v : B) := (b v : ℂ)
  let t (v : B) := g v * q v
  have hq : IsLocallyConstant q := hb.comp Complex.ofReal
  have hqt : HasCompactSupport q := hbt.comp_left Complex.ofReal_zero
  have htt : HasCompactSupport t := HasCompactSupport.of_support_subset_isCompact hqt.isCompact
    (fun x hx => subset_tsupport q (right_ne_zero_of_mul (show g x * q x ≠ 0 from hx)))
  let U : OpenSubgroup B := ⟨biStabilizer q, isOpen_biStabilizer hq hqt⟩
  let T : OpenSubgroup B := ⟨biStabilizer t, isOpen_biStabilizer (hg.comp₂ hq (· * ·)) htt⟩
  let R := A.D.Kf ⊓ U ⊓ T
  let ψ := A.weightedTest f g a b r
  have hψ (x : X) : ψ x = f (π₁ x) * (a (π₁ x) : ℂ) * t (π₂ x) * c x := by
    unfold ψ weightedTest t q c w
    rw [Complex.ofReal_mul]; ring
  have hR (k : B) (hk : k ∈ R) (x : X) :
      ψ (ofFinite F G k * x) = ψ x ∧ ψ (x * ofFinite F G k) = ψ x := by
    have h₁ := mem_biStabilizer.mp (show k ∈ biStabilizer q from hk.1.2)
    have h₂ := mem_biStabilizer.mp (show k ∈ biStabilizer t from hk.2)
    have hl (y : X) : w (ofFinite F G k * y) = w y := by
      have h : b (k * π₂ y) = b (π₂ y) := Complex.ofReal_injective (h₁ _).1
      simp only [w, map_mul, finite_ofFinite, infinite_ofFinite, one_mul, h]
    have hr' (y : X) : w (y * ofFinite F G k) = w y := by
      have h : b (π₂ y * k) = b (π₂ y) := Complex.ofReal_injective (h₁ _).2
      simp only [w, map_mul, finite_ofFinite, infinite_ofFinite, mul_one, h]
    simp only [hψ, c, map_mul, finite_ofFinite, infinite_ofFinite, one_mul, mul_one,
      (h₂ (π₂ x)).1, (h₂ (π₂ x)).2, A.mass_left _ _ hl, A.mass_right _ _ hr', and_self]
  have hf' := (isPlotSmooth_iff_contMDiff F G hd _).mp hf
  have ha'' := (isPlotSmooth_iff_contMDiff F G hd (fun x => (a x : ℂ))).mp ha
  refine ⟨⟨?_, ?_, R.toSubgroup, R.isOpen, fun k hk x => (hR k hk x).2⟩,
    ⟨tsupport w, ht, ?_⟩, ?_, ⟨W, hfin, R, inf_le_left.trans inf_le_left⟩,
    ?_, ?_, fun k hk x => (hR k hk x).1, fun k hk x => (hR k hk x).2⟩
  · have hc : Continuous c := (Complex.continuous_ofReal.comp
      (hr.continuous.comp (A.mass_continuous hw ht))).inv₀ (fun x =>
        Complex.ofReal_ne_zero.mpr (hrn x))
    exact (((hf'.continuous.comp (π₁).continuous).mul (hg.continuous.comp (π₂).continuous)).mul
      (Complex.continuous_ofReal.comp hw)).mul hc
  · intro v
    apply (isPlotSmooth_iff_contMDiff F G hd _).mpr
    have hm := (isPlotSmooth_iff_contMDiff F G hd (fun y => (A.mass w (pair F G y v) : ℂ))).mp
      (A.mass_smooth hd ha hb.continuous ht v)
    have hmc : ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℝ) ∞
        (fun x => A.mass w (pair F G x v)) := Complex.reCLM.contDiff.contMDiff.comp hm
    have hc : ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℂ) ∞ (fun x => c (pair F G x v)) := by
      apply (Complex.ofRealCLM.contDiff.contMDiff.comp ((hr.contMDiff.comp hmc).inv₀
        (fun x => hrn (pair F G x v)))).congr
      intro x
      exact (Complex.ofReal_inv _).symm
    let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ :=
      ⟨(((ContinuousLinearMap.mul ℝ ℂ).contDiff.contMDiff).comp
        contMDiff_fst).clm_apply contMDiff_snd⟩
    apply (((hf'.mul ha'').mul (contMDiff_const (c := t v))).mul hc).congr
    intro x
    change ψ (pair F G x v) = f x * (a x : ℂ) * t v * c (pair F G x v)
    rw [hψ, infinite_pair, finite_pair]
  · intro x hx
    refine ⟨x, subset_tsupport w ?_, 1, mul_one _⟩
    intro he
    apply hx
    change f (π₁ x) * g (π₂ x) * (w x : ℂ) * c x = 0
    rw [he, Complex.ofReal_zero, mul_zero, zero_mul]
  · intro x z
    have he : z.val = 1 := z.property
    change ψ (x * z.val) = ψ x * (((1 : ℂˣ)⁻¹ : ℂˣ) : ℂ)
    simp [he]
  · intro x
    change (fun k : K => ψ ((ofInfinite F G k.val)⁻¹ * x)) ∈ W
    convert W.smul_mem ((a (π₁ x) : ℂ) * t (π₂ x) * c x) (hW (π₁ x)).1 using 1
    funext k
    have hl (y : X) : w ((ofInfinite F G k.val)⁻¹ * y) = w y := by
      simp only [w, map_mul, map_inv, infinite_ofInfinite, finite_ofInfinite, inv_one, one_mul,
        show ∀ x, a (k.val⁻¹ * x) = a x from fun x => (hi k⁻¹ x).1]
    change ψ ((ofInfinite F G k.val)⁻¹ * x) =
      ((a (π₁ x) : ℂ) * t (π₂ x) * c x) * f (k.val⁻¹ * π₁ x)
    rw [hψ]
    simp only [map_mul, map_inv, infinite_ofInfinite, finite_ofInfinite, inv_one, one_mul,
      show ∀ x, a (k.val⁻¹ * x) = a x from fun x => (hi k⁻¹ x).1, c, A.mass_left _ _ hl]
    ring
  · intro x
    change (fun k : K => ψ (x * ofInfinite F G k.val)) ∈ W
    convert W.smul_mem ((a (π₁ x) : ℂ) * t (π₂ x) * c x) (hW (π₁ x)).2 using 1
    funext k
    have hr' (y : X) : w (y * ofInfinite F G k.val) = w y := by
      simp only [w, map_mul, infinite_ofInfinite, finite_ofInfinite, mul_one, show ∀ y, a (y * k.val) = a y from fun y => (hi k y).2]
    change ψ (x * ofInfinite F G k.val) =
      ((a (π₁ x) : ℂ) * t (π₂ x) * c x) * f (π₁ x * k.val)
    rw [hψ]
    simp only [map_mul, infinite_ofInfinite, finite_ofInfinite, mul_one, show ∀ y, a (y * k.val) = a y from fun y => (hi k y).2,
      c, A.mass_right _ _ hr']
    ring

/-- If a continuous central test on the closed height domain is the restriction
of a product of a smooth compact-finite archimedean function and a locally
constant finite function, it has a norm-one Hecke lift. -/
theorem exists_project_of_product (hd : SmoothOfRelativeDimension d G.X.hom)
    (hc : IsClosed (domain A.Z : Set X)) (hμ : A.dz.IsHaarMeasure)
    (φ : domain A.Z → ℂ) (hφ : φ ∈ continuousTestSubmodule (A.Z.subgroupOf (domain A.Z))
      (restrictCharacter (center_le_domain A.Z) A.ζ))
    {f : M → ℂ} {g : B → ℂ} (hf : f ∈ InfinitePlotSmoothFunctions F G)
    (hg : IsLocallyConstant g) (W : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ W]
    (hW : ∀ x : M, (fun k : K => f (k.val⁻¹ * x)) ∈ W ∧ (fun k : K => f (x * k.val)) ∈ W)
    (he : ∀ x : domain A.Z, φ x = f (π₁ x.val) * g (π₂ x.val)) :
    ∃ u : A.D.normOne, A.project u = φ := by
  obtain ⟨C, hC, hrep⟩ := A.compact_representatives hc hφ.2.2
  obtain ⟨a, ha, hac, hat, han, hap, hi⟩ := A.archWeight hd (hC.image (π₁).continuous)
  obtain ⟨b, hb, hbt, hbn, hbp⟩ := A.finiteWeight (hC.image (π₂).continuous)
  let w (x : X) := a (π₁ x) * b (π₂ x)
  have hw : Continuous w := (hac.comp (π₁).continuous).mul (hb.continuous.comp (π₂).continuous)
  have hwpos : ∀ x ∈ C, 0 < w x := fun x hx => mul_pos
    (hap _ (mem_image_of_mem _ hx)) (hbp _ (mem_image_of_mem _ hx))
  obtain ⟨r, hr, hrn, hre⟩ := A.smooth_normalizer hC hw (prod_support hat hbt)
    (fun _ => mul_nonneg (han _) (hbn _)) hwpos hμ
  let u := A.D.toNormOne ⟨_, A.weightedTest_mem hd hf hg W hW ha hac hat hb hbt hi hr hrn⟩
  have heq (z : A.Z) (x : domain A.Z) :
      φ (ofCentral A.Z z * x) = (A.ζ z : ℂ)⁻¹ * φ x :=
    hφ.2.1 ⟨ofCentral A.Z z, z.property⟩ x
  have hp (x : H) : A.project u (ofNormOne A.Z x) = φ (ofNormOne A.Z x) := by
    rw [A.project_apply, project_normOne, CentralLift.project]
    let c := (r (A.mass w x.val) : ℂ)⁻¹
    have hz (z : N) : u.val (z.val * x) * (A.ζ (inclusion A.Z z) : ℂ) =
        (w (z.val.val * x.val) : ℂ) * (φ (ofNormOne A.Z x) * c) := by
      let y := ofCentral A.Z (inclusion A.Z z) * ofNormOne A.Z x
      change f (π₁ y.val) * g (π₂ y.val) * (w y.val : ℂ) * (r (A.mass w y.val) : ℂ)⁻¹ * _ = _
      have hy : y.val = z.val.val * x.val := rfl
      rw [← he y, hy, A.mass_mul]
      unfold y c
      rw [heq]
      have hne := Circle.coe_ne_zero (A.ζ (inclusion A.Z z))
      calc
        _ = ((A.ζ (inclusion A.Z z) : ℂ) * (A.ζ (inclusion A.Z z) : ℂ)⁻¹) *
            ((w (z.val.val * x.val) : ℂ) * (φ (ofNormOne A.Z x) * (r (A.mass w x.val) : ℂ)⁻¹)) := by
          ac_rfl
        _ = _ := by rw [mul_inv_cancel₀ hne, one_mul]
    change (∫ z : N, u.val (z.val * x) * (A.ζ (inclusion A.Z z) : ℂ) ∂A.dz) = _
    simp_rw [hz]
    rw [integral_mul_const, integral_complex_ofReal]
    change (A.mass w x.val : ℂ) * (φ (ofNormOne A.Z x) * c) = _
    by_cases hx : φ (ofNormOne A.Z x) = 0
    · rw [hx, zero_mul, mul_zero]
    obtain ⟨z, hzc⟩ := hrep x hx
    have h := hre _ hzc
    rw [A.mass_mul] at h
    have hn : (A.mass w x.val : ℂ) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      exact h ▸ (show r (A.mass w x.val) ≠ 0 from hrn x.val)
    unfold c
    rw [h, mul_left_comm, mul_inv_cancel₀ hn, mul_one]
  refine ⟨u, ?_⟩
  funext x
  obtain ⟨z, hz⟩ := (mem_domain A.Z _).mp x.property
  let y : H := ⟨_, hz⟩
  have hy : ofCentral A.Z z⁻¹ * ofNormOne A.Z y = x :=
    Subtype.ext (inv_mul_cancel_left z.val x.val)
  rw [← hy, A.project_apply, project_mul, heq, ← A.project_apply u, hp]

end Langlands.TraceFormula.Ordinary.CentralDatum
