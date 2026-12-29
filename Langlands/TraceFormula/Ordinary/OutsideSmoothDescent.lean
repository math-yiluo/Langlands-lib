import Langlands.TraceFormula.Ordinary.OutsideSmoothAverage
import Langlands.TraceFormula.Ordinary.OutsideKernelHecke
import Langlands.Global.AdelicNormOneTangentFlow
import Langlands.Global.FiniteAdelicGroupCompactOpen

/-! # Smoothness of the descended adelic test -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel

open Local.ConstantTerm

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  {d e : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom)
  (hM : SmoothOfRelativeDimension e M.X.hom)

include hM in
private theorem smooth_product {a b : AdelicGroupPoints F M → ℂ}
    (ha : IsAdelicSmoothFunction F M a) (hb : IsAdelicSmoothFunction F M b) :
    IsAdelicSmoothFunction F M (fun m => a m * b m) := by
  refine ⟨ha.1.mul hb.1, fun y => ?_, ?_⟩
  · let := fun v : Langlands.Global.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F M hM
    apply (isPlotSmooth_iff_contMDiff F M hM _).mpr
    exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
      ((contMDiff_prod_module_iff (fun z => (functionInfiniteSlice F M a y z,
        functionInfiniteSlice F M b y z))).mpr
        ⟨(isPlotSmooth_iff_contMDiff F M hM _).mp (ha.2.1 y),
          (isPlotSmooth_iff_contMDiff F M hM _).mp (hb.2.1 y)⟩)
  obtain ⟨U,hU,hu⟩ := ha.2.2
  obtain ⟨V,hV,hv⟩ := hb.2.2
  exact ⟨U ⊓ V,hU.inter hV,fun u h m => congrArg₂ (· * ·) (hu u h.1 m) (hv u h.2 m)⟩

variable [LocallyOfFiniteType G.X.hom]
  (I : IwasawaChart (AdelicGroupPoints F G) (AdelicGroupPoints F M))
  (j : M ⟶ G) (f : C_c(AdelicGroupPoints F G, ℂ))
  (du : Measure I.U) (dk : Measure I.K)
  [IsFiniteMeasureOnCompacts du] [IsFiniteMeasureOnCompacts dk]
  (δ : C(AdelicGroupPoints F M, ℂ))

set_option maxHeartbeats 700000 in
include hG hM in
/-- Smoothness of Levi descent for an algebraic inclusion and a smooth density. -/
theorem smooth_descend (hi : I.i = AdelicGroupPoints.map F M G j)
    (hf : IsAdelicSmoothFunction F G f) (hδ : IsAdelicSmoothFunction F M δ) :
    IsAdelicSmoothFunction F M (descend I f du dk δ) := by
  obtain ⟨s,hs,hz⟩ := support_box I f
  let S := (Prod.snd '' s) ×ˢ (univ : Set I.K)
  have hS : IsCompact S := (hs.image continuous_snd).prod isCompact_univ
  have hm := hS.isClosed.measurableSet
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let ν := (du.prod dk).comap (Subtype.val : S → I.U × I.K)
  let : IsFiniteMeasure ν := ⟨by
    unfold ν
    rw [(MeasurableEmbedding.subtype_coe hm).comap_apply, Set.image_univ, Subtype.range_coe]
    exact hS.measure_lt_top⟩
  let l : C(S, AdelicGroupPoints F G) := ⟨fun x => x.val.2.val⁻¹, by fun_prop⟩
  let r : C(S, AdelicGroupPoints F G) := ⟨fun x => x.val.1.val * x.val.2.val, by fun_prop⟩
  have he : ⇑(descend I f du dk δ) = (fun m => δ m *
      ∫ x, f (l x * AdelicGroupPoints.map F M G j m * r x) ∂ν) := by
    funext m
    rw [descend_apply]
    congr 1
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (fun p hp =>
      hz m p.1 (fun h => hp ⟨⟨(m,p.1),h,rfl⟩,mem_univ _⟩) p.2 p.2),
      ← integral_subtype_comap hm, hi]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp only [l, r, ContinuousMap.coe_mk, mul_assoc])
  rw [he]
  exact smooth_product hM hδ (smooth_average ν j l r hG hM hf)

/-- A real power of the adelic absolute value of a rational character. -/
def heightDensity (F : Type) [Field F] [NumberField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    (χ : rationalCharacters M) (c : ℝ) : C(AdelicGroupPoints F M, ℂ) :=
  ⟨fun m => (Real.exp (c * characterLog F M m χ) : ℂ),
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_characterLog_eval F M χ)))⟩

variable [LocallyOfFiniteType M.X.hom] (χ : rationalCharacters M) (c : ℝ)

include hM in
theorem smooth_heightDensity : IsAdelicSmoothFunction F M (heightDensity F χ c) := by
  let K := FiniteAdelicGroupPoints.compactOpenSubgroup F M
  refine ⟨(heightDensity F χ c).continuous, fun b => ?_, K.toSubgroup, K.isOpen, ?_⟩
  · let := fun v : Langlands.Global.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F M hM
    apply (isPlotSmooth_iff_contMDiff F M hM _).mpr
    have hs : ContDiff ℝ ∞ (fun t : ℝ => (Real.exp (c * t) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    refine (hs.contMDiff.comp ((contMDiff_infiniteCharacterLog F M hM χ).add
      (contMDiff_const (c := characterLog F M (ofFinite F M b) χ)))).congr ?_
    intro a
    have hp : ofInfinite F M a * ofFinite F M b = pair F M a b := by
      rw [ofInfinite_eq_pair, ofFinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one, one_mul]
    simp only [Function.comp_apply, functionInfiniteSlice, heightDensity, ContinuousMap.coe_mk,
      ← hp, characterLog_mul]
    rfl
  · intro u hu m
    have hc : IsCompact ((K.toSubgroup.map (ofFinite F M).toMonoidHom) :
        Set (AdelicGroupPoints F M)) :=
      (FiniteAdelicGroupPoints.isCompact_compactOpenSubgroup F M).image (ofFinite F M).continuous
    have hz := characterLog_eq_zero_on_compactSubgroup F M _ hc
      (x := ofFinite F M u) ⟨u,hu,rfl⟩
    simp only [heightDensity, ContinuousMap.coe_mk, characterLog_mul, hz, add_zero]

include hG hM in
/-- Ordinary Hecke tests descend smoothly with a rational character density. -/
theorem smooth_descend_ordinary (D : TestCompacts F G) (a : D.ordinary.space)
    (hi : I.i = AdelicGroupPoints.map F M G j) :
    IsAdelicSmoothFunction F M (descend I (adelicTest D a) du dk (heightDensity F χ c)) :=
  smooth_descend hG hM I j _ du dk _ hi (D.isTest a).1 (smooth_heightDensity hM χ c)

end Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel
