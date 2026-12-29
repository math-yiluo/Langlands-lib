import Langlands.TraceFormula.TwistedDiscrete.MaximalFaceCoordinate
import Langlands.Global.AdelicParabolicQuotientSplitPairing

/-! # Pairing a maximal cutoff with a continuous rational function -/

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
local notation "Δf" => simpleFinset ν hG hi
local notation "Δ" => simpleRelativeRoots i ν
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "ht" => height hi hK hρ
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
local notation "p" => Standard.parabolicHom i ν (S.val : Set (characterLattice T))
local notation "Γ" => parabolicRationalNormOneSubgroup p
local notation "dP" => LeftCosetSpace.haarQuotientMeasure Γ (isDiscrete_parabolicRationalNormOneSubgroup p)
set_option quotPrecheck false in
local notation "κ" => Idempotence.cutoffKernel hG hi D hK hρ (S.val : Set (characterLattice T))
set_option quotPrecheck false in
local notation "ct" => (𝓕).constantTerm J
local notation "z" => maximalBoundaryPoint hG hi hν S (K := K)
set_option quotPrecheck false in
local notation "dY" => (𝓕).leviCompactMeasure J hK₀
local notation "C" => ContinuousRationalFunctions F G
local notation "ev" => evaluate F G
local notation "R" => AdelicGroupPoints.rationalSubgroup F G

/-- The modular density in the real coordinate of a maximal face. -/
def maximalFaceDensity (t : ℝ) : ℝ :=
  ((𝓕).relativeSplitCoordinateDensity J (fun _ => t)).toReal

local notation "δ" => maximalFaceDensity hG hi hν S

/-- Inner integral of the paired constant terms including the modular factor. -/
def maximalFacePairing (f g : C) (t : ℝ) : ℂ :=
  δ t • ∫ y, conj (ct (ev f) (z t y)) * ct (ev g) (z t y) ∂dY

local notation "pair" => maximalFacePairing hG hi hν hK S

/-- The modular factor is absorbed equally into the two normalized boundary values. -/
theorem maximalFacePairing_eq_inner {f g : C} {t : ℝ} {u v : Lp ℂ 2 dY}
    (hf : ∀ᵐ y ∂dY, Real.sqrt (δ t) • ct (ev f) (z t y) = u y)
    (hg : ∀ᵐ y ∂dY, Real.sqrt (δ t) • ct (ev g) (z t y) = v y) :
    pair f g t = ⟪u, v⟫_ℂ := by
  rw [maximalFacePairing, MeasureTheory.L2.inner_def, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [hf, hg] with y hy hy'
  have hδ : 0 ≤ δ t := ENNReal.toReal_nonneg
  rw [← hy, ← hy', inner_smul_left_eq_smul, inner_smul_right_eq_smul, smul_smul,
    Real.mul_self_sqrt hδ, RCLike.inner_apply']

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- Continuous rational representatives satisfy the local hypotheses for truncation. -/
theorem locallyBoundedInvariant_of_continuousRational (f : C) : IsLocallyBoundedInvariant R (ev f) := by
  have hc : Continuous (ev f) := f.property
  refine ⟨hc.measurable, ?_, ?_⟩
  · intro Z hZ
    obtain ⟨r, hr⟩ := (hZ.image hc.norm).bddAbove
    exact ⟨r, fun x hx => hr ⟨x, hx, rfl⟩⟩
  · rintro a ⟨b, hb⟩ x
    rw [← hb]
    exact f.val.property b x

/-- Each maximal parabolic has one normalization independent of the cutoff and the two rows.
Integrability of the one-sided product gives absolute integrability of the resulting pairing. -/
theorem exists_maximalFaceIntegral :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (Tp : V T) (f g : C),
      Integrable (fun q : LeftCosetSpace Γ => κ Tp (ev g) q.out.val * conj (ev f q.out.val)) dP →
      IntegrableOn (pair f g) (Set.Ioi (ω α₀ Tp)) ∧
      (∫ q : LeftCosetSpace Γ, κ Tp (ev g) q.out.val * conj (ev f q.out.val) ∂dP) =
        (c : ℂ) * ∫ t in Set.Ioi (ω α₀ Tp), pair f g t := by
  obtain ⟨c, hc, h⟩ := (𝓕).exists_integral_parabolicQuotient_pairing_eq_split J hK₀
  refine ⟨c, hc, fun Tp f g hint => ?_⟩
  have hg := locallyBoundedInvariant_of_continuousRational g
  have hS := (Finset.mem_filter.mp S.property).1
  obtain ⟨hm, hP⟩ := properCutoff_properties hG hi hν D hK hρ Tp hg hS
  have hcomp : (𝓕).iU J ≫ (𝓕).p J = Standard.unipotentHom i ν S.val :=
    Standard.unipotentToParabolic_comp i ν S.val
  have hN : ∀ (n : AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range ((𝓕).iU J ≫ (𝓕).p J))) (x : A), κ Tp (ev g) (n.val * x) = κ Tp (ev g) x := by
    rw [hcomp]
    exact Idempotence.cutoffKernel_radical_mul hG hi hν hK hρ D (J).property Tp _ hg.2.2
  obtain ⟨-, hInt, heq⟩ := h (κ Tp (ev g)) f hm hP hN hint
  let H (x : B → ℝ) := ((𝓕).relativeSplitCoordinateDensity J x).toReal •
    ∫ y : Y, (𝓕).averagedSectionPairing J (κ Tp (ev g)) f
      ((𝓕).relativeSplitPoint J ((eB).symm x) * (mG y.1.val * y.2.val)) ∂dY
  have hreal : (fun t : ℝ => H (fun _ => t)) = (Set.Ioi (ω α₀ Tp)).indicator (pair f g) := by
    funext t
    have hct : ct (ev g) = constantTerm F i ν S.val (ev g) :=
      congrFun (Idempotence.subgroupConstantTerm_congr_hom (F := F) hcomp) _
    have hprod (y : Y) : (𝓕).averagedSectionPairing J (κ Tp (ev g)) f (z t y) =
        conj (ct (ev f) (z t y)) * (ct (ev g) (z t y) * χ Tp (z t y)) := by
      rw [StandardParabolicFamily.averagedSectionPairing, hct, mul_comm]
      rfl
    change δ t • (∫ y, (𝓕).averagedSectionPairing J (κ Tp (ev g)) f (z t y) ∂dY) = _
    by_cases ht' : ω α₀ Tp < t
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht')]
      simp only [hprod, cutoff_maximalBoundaryPoint hG hi hν D hK hρ S, ite_eq_left ht', mul_one,
        maximalFacePairing]
    · rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp ht')]
      simp only [hprod, cutoff_maximalBoundaryPoint hG hi hν D hK hρ S, ite_eq_right ht', mul_zero,
        integral_zero, smul_zero]
  constructor
  · rw [← integrable_indicator_iff measurableSet_Ioi, ← hreal]
    exact maximalFace_integrable hG hi hν S (f := H) hInt
  · have hval : (∫ q : LeftCosetSpace Γ, κ Tp (ev g) q.out.val * conj (ev f q.out.val) ∂dP) =
        (c : ℂ) * ∫ x, H x := by
      simp only [H, Complex.real_smul]
      exact heq
    rw [hval, maximalFace_integral hG hi hν S, hreal, integral_indicator measurableSet_Ioi]

set_option quotPrecheck false in
local notation "Faces" => ↥(maximalCutoffFaces ν hG hi)
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "Q" => NormOneRationalQuotient F G
local notation "m" => normOneRationalQuotientHaarMeasure F G
local notation "U" => canonicalNormOnePullback hG

/-- All constant terms at standard parabolics of relative corank greater than one vanish. -/
def VanishingLowerConstantTerms (f : A → ℂ) : Prop :=
  ∀ R₀ ∈ (Δf).powerset.erase Δf, (Δf).card - R₀.card ≠ 1 →
    ∀ x, constantTerm F i ν R₀ f x = 0

/-- The one-sided integrability hypothesis, restricted to maximal faces. -/
def HasMaximalCutoffIntegrals (Tp : V T) (f g : C) : Prop :=
  ∀ R₀ ∈ maximalCutoffFaces ν hG hi,
    let P := Standard.parabolicHom i ν (R₀ : Set (characterLattice T))
    let Γ₀ := parabolicRationalNormOneSubgroup P
    Integrable (fun q : LeftCosetSpace Γ₀ => Idempotence.cutoffKernel hG hi D hK hρ R₀ Tp (ev g)
      q.out.val * conj (ev f q.out.val))
      (LeftCosetSpace.haarQuotientMeasure Γ₀ (isDiscrete_parabolicRationalNormOneSubgroup P))

/-- Simultaneous one-dimensional integrals for the full tail in the sector with
vanishing lower constant terms. The constants work for every truncation parameter. -/
theorem exists_integral_maximalFaces :
    ∃ c : Faces → ℝ≥0, (∀ j, 0 < c j) ∧
      ∀ (Tp : V T) (W : Submodule ℂ E) [CompleteSpace W],
      IsCanonicalTruncation hG hi D hK hρ Tp W → ∀ (u v : E) (f g : C),
      (U u : Q → ℂ) =ᵐ[m] normOneRationalRestriction (ev f) →
      (U v : Q → ℂ) =ᵐ[m] normOneRationalRestriction (ev g) →
      VanishingLowerConstantTerms hG hi (ν := ν) (ev g) →
      HasMaximalCutoffIntegrals hG hi D hK hρ Tp f g →
      ⟪u, v - W.starProjection v⟫_ℂ = ∑ j : Faces, (c j : ℂ) *
        ∫ t in Set.Ioi (ω (maximalFaceRoot hG hi j) Tp), maximalFacePairing hG hi hν hK j f g t := by
  choose c hc h using exists_maximalFaceIntegral hG hi hν D hK hρ
  refine ⟨c, hc, ?_⟩
  intro Tp W _ hW u v f g hu hv hz hI
  rw [hW.unfold_maximal hν (locallyBoundedInvariant_of_continuousRational f)
    (locallyBoundedInvariant_of_continuousRational g) hu hv hz hI, ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun j _ => (h j Tp f g (hI j.val j.property)).2

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
