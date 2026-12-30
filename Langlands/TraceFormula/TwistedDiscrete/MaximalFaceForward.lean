import Langlands.TraceFormula.TwistedDiscrete.MaximalFaceIntegral
import Langlands.Global.AdelicLeviConstantTermPairing

/-! # Forward square integrability at a maximal face -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Pointwise InnerProductSpace NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.RestrictionSplitCentre Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

/-- The product integral controls almost every forward affine ray, with a
single exceptional set for all starting points and positive speeds. -/
theorem ae_memLp_forward_of_diagonal {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {ν : Measure Ω} [SFinite ν] {u : Ω → ℝ → ℂ}
    (hc : Continuous fun z : ℝ × Ω => u z.2 z.1) {r : ℝ}
    (hi : ∀ᵐ t ∂volume.restrict (Set.Ioi r), Integrable (fun y => ‖u y t‖ ^ 2) ν)
    (ho : IntegrableOn (fun t => ∫ y, ‖u y t‖ ^ 2 ∂ν) (Set.Ioi r)) :
    ∀ᵐ y ∂ν, ∀ a b : ℝ, 0 < b →
      MemLp (fun t => u y (a + b * t)) 2 (volume.restrict (Set.Ici 0)) := by
  have hprod : Integrable (fun z : ℝ × Ω => ‖u z.2 z.1‖ ^ 2)
      ((volume.restrict (Set.Ioi r)).prod ν) := by
    refine (integrable_prod_iff (hc.norm.pow 2).aestronglyMeasurable).mpr ⟨hi, ?_⟩
    simpa only [IntegrableOn, Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] using ho
  filter_upwards [hprod.prod_left_ae] with y hy
  intro a b hb
  have hgc : Continuous fun t : ℝ => u y (a + b * t) :=
    hc.comp (show Continuous (fun t : ℝ => (a + b * t, y)) by fun_prop)
  rw [memLp_two_iff_integrable_sq_norm hgc.aestronglyMeasurable]
  apply integrableOn_Ici_iff_integrableAtFilter_atTop.mpr
  refine ⟨⟨Set.Ioi ((r - a) / b), Ioi_mem_atTop _, ?_⟩,
    (hgc.norm.pow 2).continuousOn.locallyIntegrableOn measurableSet_Ici⟩
  have hi' : IntegrableOn (fun t => ‖u y t‖ ^ 2) (Set.Ioi r) := hy
  have hw := ((hi'.integrable_indicator measurableSet_Ioi).comp_add_left a).comp_mul_left' hb.ne'
  refine hw.integrableOn.congr_fun (fun t ht => Set.indicator_of_mem ?_ _) measurableSet_Ioi
  change r < a + b * t
  rw [add_comm, ← sub_lt_iff_lt_add, mul_comm]
  exact (div_lt_iff₀ hb).mp ht

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
local notation "A" => AdelicGroupPoints F G

variable (S : ↥(maximalCutoffFaces ν hG hi))
open scoped Classical
local notation "Δ" => simpleRelativeRoots i ν
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "ω" => ArthurRelative.weight hG hi ν D Δ
local notation "χ" => chamberCutoff hG hi D hK hρ (S.val : Set (characterLattice T))
local notation "α₀" => maximalFaceRoot hG hi S
local notation "J" => maximalFaceIndex hG hi S
set_option quotPrecheck false in
local notation "B" => (𝓕).relativeSimpleRoots J
set_option quotPrecheck false in
local notation "M" => (𝓕).M J
local notation "Y" => normOneSubgroup F M × K
set_option quotPrecheck false in
local notation "mG" => map F M G ((𝓕).l J ≫ (𝓕).p J)
set_option quotPrecheck false in
local notation "eB" => (𝓕).relativeSplitCoordinatesEquiv J
local notation "hK₀" => isIwasawaCompact_familyBot hG hi hν hK
open scoped ComplexConjugate
set_option quotPrecheck false in
local notation "κ" => Idempotence.cutoffKernel hG hi D hK hρ (S.val : Set (characterLattice T))
set_option quotPrecheck false in
local notation "ct" => (𝓕).constantTerm J
local notation "z" => maximalBoundaryPoint hG hi hν S (K := K)
set_option quotPrecheck false in
local notation "dY" => (𝓕).leviCompactMeasure J hK₀
local notation "C" => ContinuousRationalFunctions F G
local notation "ev" => evaluate F G
local notation "δ" => maximalFaceDensity hG hi hν S
local notation "pair" => maximalFacePairing hG hi hν hK S
open Langlands.Global.PositiveRealTorus

/-- The maximal constant term in the real coordinate for Lebesgue measure. -/
def maximalFaceProfile (f : C) (y : Y) (t : ℝ) : ℂ :=
  Real.sqrt (δ t) • ct (ev f) (z t y)

local notation "P" => maximalFaceProfile hG hi hν S (K := K)

theorem continuous_maximalFaceDensity : Continuous (δ) := by
  have he (t : ℝ) : δ t = Real.exp (∑ β : B, t * (𝓕).relativeSplitDensityCoefficient J β) := by
    rw [maximalFaceDensity, (𝓕).relativeSplitCoordinateDensity_eq,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [funext he]
  fun_prop

theorem continuous_maximalBoundaryPoint : Continuous fun a : ℝ × Y => z a.1 a.2 := by
  have h : Continuous fun t : ℝ => (eB).symm (fun _ => t) :=
    (eB).symm.continuous.comp (continuous_pi fun _ => continuous_id)
  have h₁ := (mG).continuous.comp ((positivePointMap F M ((𝓕).A J) ((𝓕).a J)).continuous.comp
    (continuous_subtype_val.comp h))
  unfold maximalBoundaryPoint StandardParabolicFamily.relativeSplitAdelicPoint
  exact (h₁.comp continuous_fst).mul (((mG).continuous.comp
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).mul
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

theorem continuous_maximalFaceProfile (f : C) : Continuous fun a : ℝ × Y => P f a.2 a.1 :=
  ((continuous_maximalFaceDensity hG hi hν S).comp continuous_fst).sqrt.smul
    (((𝓕).continuous_constantTerm J f).comp (continuous_maximalBoundaryPoint hG hi hν S))

/-- The norm of the diagonal pairing is the integral of the squared profile. -/
theorem maximalFacePairing_diagonal (f : C) (t : ℝ) :
    ‖pair f f t‖ = ∫ y, ‖P f y t‖ ^ 2 ∂dY := by
  have he : pair f f t = ((∫ y, ‖P f y t‖ ^ 2 ∂dY : ℝ) : ℂ) := by
    rw [maximalFacePairing, ← integral_smul, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change δ t • (conj (ct (ev f) (z t y)) * ct (ev f) (z t y)) = (↑(‖P f y t‖ ^ 2) : ℂ)
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, maximalFaceProfile,
      norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (show 0 ≤ δ t from ENNReal.toReal_nonneg), Complex.real_smul, Complex.ofReal_mul]
  rw [he, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]

private theorem ae_integrable_maximalFaceProfile {Tp : V T} {f : C}
    (hint : HasMaximalCutoffIntegrals hG hi D hK hρ Tp f f) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi (ω α₀ Tp)), Integrable (fun y => ‖P f y t‖ ^ 2) dY := by
  obtain ⟨c, -, h⟩ := (𝓕).exists_integral_parabolicQuotient_pairing_eq_split J hK₀
  obtain ⟨hm, hP⟩ := properCutoff_properties hG hi hν D hK hρ Tp
    (locallyBoundedInvariant_of_continuousRational f) (Finset.mem_filter.mp S.property).1
  have hcomp : (𝓕).iU J ≫ (𝓕).p J = Standard.unipotentHom i ν S.val :=
    Standard.unipotentToParabolic_comp i ν S.val
  have hN : ∀ (n : AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range ((𝓕).iU J ≫ (𝓕).p J))) (x : A), κ Tp (ev f) (n.val * x) = κ Tp (ev f) x := by
    rw [hcomp]
    exact Idempotence.cutoffKernel_radical_mul hG hi hν hK hρ D (J).property Tp _
      (locallyBoundedInvariant_of_continuousRational f).2.2
  have hi' := (h (κ Tp (ev f)) f hm hP hN (hint S.val S.property)).1
  let ft : Fintype (↥B) := inferInstance
  let : Unique (↥B) := maximalFaceUnique hG hi hν S
  have hmp := (volume_preserving_funUnique (↥B) ℝ).symm
  rw [show (Unique.fintype : Fintype (↥B)) = ft from Subsingleton.elim _ _] at hmp
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hmp.quasiMeasurePreserving.ae hi'] with t ht
  intro hgt
  change Integrable (fun y : Y => (𝓕).averagedSectionPairing J (κ Tp (ev f)) f (z t y)) dY at ht
  refine (ht.norm.const_mul (δ t)).congr (Eventually.of_forall fun y => ?_)
  have hct : ct (ev f) = constantTerm F i ν S.val (ev f) :=
    congrFun (Idempotence.subgroupConstantTerm_congr_hom (F := F) hcomp) _
  have he : κ Tp (ev f) (z t y) = ct (ev f) (z t y) := by
    rw [hct]
    change _ * χ Tp (z t y) = _
    rw [cutoff_maximalBoundaryPoint hG hi hν D hK hρ S, ite_eq_left (Set.mem_Ioi.mp hgt), mul_one]
  simp only [StandardParabolicFamily.averagedSectionPairing, he, norm_mul, RCLike.norm_conj,
    maximalFaceProfile, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (show 0 ≤ δ t from ENNReal.toReal_nonneg)]
  rw [sq]

/-- A single diagonal cutoff gives forward square integrability simultaneously
for every base and positive speed. -/
theorem memLp_maximalFaceProfile {Tp : V T} {f : C}
    (hint : HasMaximalCutoffIntegrals hG hi D hK hρ Tp f f) :
    ∀ᵐ y ∂dY, ∀ a b : ℝ, 0 < b →
      MemLp (fun t => P f y (a + b * t)) 2 (volume.restrict (Set.Ici 0)) := by
  have : SFinite dY := by unfold StandardParabolicFamily.leviCompactMeasure; infer_instance
  obtain ⟨c, -, hi'⟩ := exists_maximalFaceIntegral hG hi hν D hK hρ S
  have ho := (hi' Tp f f (hint S.val S.property)).1.norm
  refine ae_memLp_forward_of_diagonal (u := P f) (continuous_maximalFaceProfile hG hi hν S f)
    (ae_integrable_maximalFaceProfile hG hi hν D hK hρ S hint) ?_
  exact ho.congr (Eventually.of_forall fun t => maximalFacePairing_diagonal hG hi hν hK S f t)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
