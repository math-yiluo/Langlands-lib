import Langlands.TraceFormula.Ordinary.CompactFiniteConvolution
import Langlands.TraceFormula.Ordinary.ArchWeightApproximation
import Langlands.Representation.Archimedean.CompactRepresentativeDensity
import Langlands.Global.AdelicCompactKernelAverage

/-! Approximation in integral norm by smooth left compact-finite tests. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj Pointwise
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.ArthurTruncation Langlands.Global.AdelicSiegelFactors
open Langlands.CompactIwasawa Langlands.Stabilization.Geometric
open Langlands.CompactRepresentativeWeights Langlands.FiniteVectors

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete TwistedDiscrete.ProperLevi

private theorem exists_weight_uniform {K Y : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (m : Measure K) [m.IsHaarMeasure] [m.InnerRegularCompactLTTop]
    [TopologicalSpace Y] [CompactSpace Y] (P : C(K × Y, ℂ)) {δ : ℝ} (hd : 0 < δ) :
    ∃ w : C(K, ℂ),
      FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => fun l => w (k⁻¹ * l))) ∧
      ∀ y : Y, ‖(∫ k, w k * P (k, y) ∂m) - P (1, y)‖ ≤ δ := by
  have hc := Arch.mem_closure_kernelAverage m (fun _ : Unit => P) 1
    (Langlands.Archimedean.dense_finiteWeights_of_haar m)
  have hc' : P.curry 1 ∈ closure (Arch.kernelAverage m P ''
      (finiteWeights (K := K) : Set C(K, ℂ))) := by
    have he := image_closure_subset_closure_image (continuous_apply () :
      Continuous (fun f : Unit → C(Y, ℂ) => f ())) ⟨_, hc, rfl⟩
    simpa only [image_image] using he
  obtain ⟨_, ⟨w, hw, rfl⟩, hw'⟩ := Metric.mem_closure_iff.mp hc' δ hd
  refine ⟨w, ?_, fun y => ?_⟩
  · let L : C(K, ℂ) →ₗ[ℂ] (K → ℂ) := ContinuousMap.coeFnLinearMap ℂ
    have : Module.Finite ℂ (orbitSpan leftRegular w) := hw
    apply Submodule.finiteDimensional_of_le (S₂ := (orbitSpan leftRegular w).map L)
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact ⟨leftRegular k w, action_mem_orbitSpan leftRegular k w, rfl⟩
  · rw [dist_comm] at hw'
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist y).trans hw'.le

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "H" => AdelicGroupPoints F G
local notation "dg" => (Measure.haar : Measure H)
local notation "jInf" => ContinuousMonoidHom.toMonoidHom (ofInfinite F G)
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)

/-- A common support bound for all compact averages of a test and for the test itself. -/
def compactTranslateSupport (K : Subgroup H) (t : CompactTest F G) : Set H :=
  (ofInfinite F G '' (K.comap jInf : Set (InfiniteAdelicGroupPoints F G))) * tsupport t.val ∪
    tsupport t.val

theorem exists_leftCompactFinite_L1 {K : Subgroup H} (hK : IsMaximalCompactSubgroup F G K)
    {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
    (t : CompactTest F G) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : CompactTest F G, LeftCompactFinite K f ∧
      (∫ x, ‖f.val x - t.val x‖ ∂dg) < ε := by
  let U := K.comap jInf
  have hu : IsCompact (U : Set (InfiniteAdelicGroupPoints F G)) :=
    hK.isMaximalCompact_comap_ofInfinite.1
  let : CompactSpace U := isCompact_iff_compactSpace.mp hu
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let m : Measure U := Measure.haar
  let D := compactTranslateSupport K t
  have hc : IsCompact D :=
    ((hu.image (ofInfinite F G).continuous).mul t.property.2.1).union t.property.2.1
  let : CompactSpace D := isCompact_iff_compactSpace.mp hc
  have hD := hc.isClosed.measurableSet
  let b := (dg).real D
  have hb : 0 < b + 1 := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
  let δ := ε / (b + 1)
  have hd : 0 < δ := div_pos hε hb
  let P : C(U × D, ℂ) := ⟨fun p => t.val ((ofInfinite F G p.1.val)⁻¹ * p.2.val),
    t.property.1.1.comp (((ofInfinite F G).continuous.comp
      (continuous_subtype_val.comp continuous_fst)).inv.mul
      (continuous_subtype_val.comp continuous_snd))⟩
  obtain ⟨w, hw, hnear⟩ := exists_weight_uniform m P hd
  let f : CompactTest F G := ⟨leftCompactKernelAverage m w t.val,
    isAdelicTestFunction_leftCompactKernelAverage m hs w t.property⟩
  have hfin : LeftCompactFinite K f :=
    isInfiniteSubgroupFiniteFunction_leftCompactKernelAverage_inv m w
      ⟨t.val, t.property.1.1⟩ hw
  have hle (x : H) : ‖f.val x - t.val x‖ ≤ D.indicator (fun _ => δ) x := by
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
      have he : P (1, ⟨x, hx⟩) = t.val x := by
        change t.val ((ofInfinite F G (1 : InfiniteAdelicGroupPoints F G))⁻¹ * x) = _
        rw [map_one, inv_one, one_mul]
      have hn := hnear ⟨x, hx⟩
      rw [he] at hn
      exact hn
    · have hz : f.val x = 0 := by
        apply integral_eq_zero_of_ae
        refine Eventually.of_forall fun k => ?_
        by_contra hne
        have ht : t.val ((ofInfinite F G k.val)⁻¹ * x) ≠ 0 := (mul_ne_zero_iff.mp hne).2
        exact hx (Or.inl ⟨ofInfinite F G k.val, ⟨k.val, k.property, rfl⟩,
          (ofInfinite F G k.val)⁻¹ * x, subset_tsupport _ ht, by simp⟩)
      rw [indicator_of_notMem hx, hz, image_eq_zero_of_notMem_tsupport (fun h => hx (Or.inr h))]
      simp
  have hind : Integrable (D.indicator (fun _ => δ)) dg :=
    (integrable_indicator_iff hD).mpr (integrableOn_const (hs := hc.measure_lt_top.ne))
  refine ⟨f, hfin, lt_of_le_of_lt (integral_mono_ae (f.integrable.sub t.integrable).norm
    hind (Eventually.of_forall hle)) ?_⟩
  rw [integral_indicator_const δ hD, smul_eq_mul]
  exact (mul_lt_mul_of_pos_right (lt_add_one b) hd).trans_eq (by
    change (b + 1) * (ε / (b + 1)) = ε
    rw [mul_comm, div_mul_cancel₀ _ hb.ne'])

variable (hG : IsConnectedReductive G)

theorem discreteAction_dist_le (f t : CompactTest F G) :
    dist (canonicalDiscreteIntegratedAction F G hG f.val f.integrable)
      (canonicalDiscreteIntegratedAction F G hG t.val t.integrable) ≤
      ∫ x, ‖f.val x - t.val x‖ ∂dg := by
  let π := canonicalL2BoundedRightAction hG
  have hn : ∀ g x, ‖π g x‖ = ‖x‖ := norm_canonicalL2RightAction hG
  have hm : ∀ x, AEStronglyMeasurable (fun g => π g x) dg :=
    fun x => (continuous_canonicalL2RightAction_orbit hG x).aestronglyMeasurable
  let R := integratedIsometricAction dg π hn hm
  let V := discreteSpectrum F G hG
  have hsub : R f.val f.integrable - R t.val t.integrable =
      R (fun g => f.val g - t.val g) (f.integrable.sub t.integrable) := by
    apply ContinuousLinearMap.ext
    intro x
    change (∫ g, f.val g • π g x ∂dg) - (∫ g, t.val g • π g x ∂dg) =
      ∫ g, (f.val g - t.val g) • π g x ∂dg
    rw [← integral_sub (isometricActionIntegrand_integrable dg π hn hm f.val f.integrable x)
      (isometricActionIntegrand_integrable dg π hn hm t.val t.integrable x)]
    simp only [sub_smul]
  let A := R (fun g => f.val g - t.val g) (f.integrable.sub t.integrable)
  have he : canonicalDiscreteIntegratedAction F G hG f.val f.integrable -
      canonicalDiscreteIntegratedAction F G hG t.val t.integrable =
      V.orthogonalProjectionOnto ∘L A ∘L V.subtypeL := by
    dsimp only [A]
    rw [← hsub, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    rfl
  refine ((dist_eq_norm (canonicalDiscreteIntegratedAction F G hG f.val f.integrable)
    (canonicalDiscreteIntegratedAction F G hG t.val t.integrable)).trans
      (congrArg norm he)).trans_le ?_
  refine (ContinuousLinearMap.opNorm_comp_le V.orthogonalProjectionOnto (A ∘L V.subtypeL)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) V.orthogonalProjectionOnto_norm_le).trans ?_)
  refine (ContinuousLinearMap.opNorm_comp_le A V.subtypeL).trans
    ((mul_le_of_le_one_right (norm_nonneg _) V.norm_subtypeL_le).trans ?_)
  exact integratedIsometricAction_norm_le dg π hn hm _ (f.integrable.sub t.integrable)

variable [IsAffineHom G.X.hom] {D : InductionData F G}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)

include hi hν in
/-- Geometric hypotheses implying compactness on the entire discrete spectrum. -/
theorem canonicalCompactTests_of_iwasawa
    (hK : IsParabolicIwasawaCompact F G (Standard.parabolicScheme i ν ∅)
      (Standard.parabolicHom i ν ∅) D.K)
    (hpos : ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      IsSiegelAlgebraicSetup F G T i ν T₀ j → IsPositiveTorusCompatible F G T i ν T₀ j D.K)
    (hr : 0 < D.N) {a : ℕ} (atlas : NormOneLieAtlas F G D.hsmooth a) :
    CanonicalCompactTests D.hG := by
  intro t
  apply isClosed_setOfPred_isCompactOperator.closure_subset
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨f, hf, hdist⟩ := exists_leftCompactFinite_L1 D.hmax D.hsmooth t hε
  exact ⟨_, hf.compact hi hν hK hpos hr atlas, (dist_comm _ _).trans_lt
    ((discreteAction_dist_le D.hG f t).trans_lt hdist)⟩

end Langlands.TraceFormula.Ordinary
