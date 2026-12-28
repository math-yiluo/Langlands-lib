import Langlands.TraceFormula.Ordinary.StrictOrbitBounds
import Langlands.Global.AdelicLocalFinitenessChamberWeights
import Langlands.Global.AdelicIntertwiningImaginaryUnitarityReduction
import Langlands.Global.AdelicRegularizedTruncatedInnerProductAlternatingSum
import Langlands.Global.AdelicRelativeTruncationSplitOrbit
import Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermSplittingExponents

/-! Strict decay and the real parts of mixed exponents at a single step. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj InnerProductSpace Classical TensorProduct
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.Global.RestrictionSplitCentre Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.InfiniteAdelicGroupPoints

namespace Langlands.TraceFormula.Ordinary

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [hiMono : Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅)) (g : LocalFinitenessGroupDatum i ν)

local notation "Δ" => simpleRelativeRoots i ν
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "Idx" => Langlands.Global.StandardIndex F G i ν
local notation "pt" => AdelicGroupPoints.map F T.toGrp G i
local notation "height₀" => height hi hK hρ
local notation "expon" => truncatedInnerProductExponent F i ν hG hi hν D

/-- Strict decay of a single raw label along each omitted step after division
by the half modulus. -/
def StrictStepLabel (J : Idx) (lam : ComplexCharacterParameter F ((𝓕).P J)) : Prop :=
  ∀ (α : Δ), α.val ∉ J.val → ∀ x ∈ (𝓕).positiveSplitComponent J,
    AdelicGroupPoints.map F ((𝓕).P J) G ((𝓕).p J) x = pt (g.t α) →
      ‖parameterPower F ((𝓕).P J) lam x‖ < ‖(𝓕).halfModulus J x‖

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] hiMono in
include hG hν in
private theorem step_heights (α : Δ) (β : Δ) :
    eval T β.val (height₀ (pt (g.t α))) = if β = α then localFinitenessRootStep i ν g.t α else 0 := by
  obtain ⟨e, he, _, hstep, _⟩ := localFinitenessTorusCoordinates i ν hG hi hν g.u g.t g.z
    g.isLocalFinitenessGroupData
  rw [eval_height_torus, realParameterPairing_tmul, one_mul]
  split_ifs with h
  · subst β
    rfl
  have ht := he (characterLog F T.toGrp (g.t α)) β
  simp only [(hstep α).2, Pi.single_eq_of_ne h] at ht
  exact (div_eq_zero_iff.mp ht.symm).resolve_right (hstep β).1.ne'

include hiMono D hK hρ in
/-- A label for a zero summand, available even for identically vanishing
constant terms. Subtract the sum of the simple roots on the parabolic's
split space from the half-modulus parameter. -/
theorem exists_strictStepLabel (J : Idx) :
    ∃ lam : ComplexCharacterParameter F ((𝓕).P J), StrictStepLabel hG hi hν g J lam := by
  let _ := (𝓕).affineP J
  let _ := (𝓕).finiteTypeP J
  let r : ParabolicRootPresentation ((𝓕).p J) ((𝓕).l J) ((𝓕).a J) :=
    ⟨⟨T, i, ν, J.val, (𝓕).f J⟩, (𝓕).isCompatible J⟩
  have := (r.rationalCharacters_free_finite hG).1
  have := (r.rationalCharacters_free_finite hG).2
  let M := (toCharacterDual F i ν J.val).domRestrict (rootAnnihilator T J.val)
  let E := LinearEquiv.ofBijective M (parabolicSpacesComparison F G hG T i hi ν hν D
    J.val J.property).2.2.2.2
  have : Finite Δ := (𝓕).finite_simpleRoots.to_subtype
  let _ := Fintype.ofFinite (↥Δ)
  let A : V T →ₗ[ℝ] ℝ := ∑ β : Δ, eval T β.val
  obtain ⟨c, hc⟩ := realParameterPairing_surjective F ((𝓕).P J)
    ((A.domRestrict (rootAnnihilator T J.val)).comp E.symm.toLinearMap)
  refine ⟨halfModulusParameter F _ - realToComplexParameter _ c, ?_⟩
  intro α ha x _ hx
  let v := height₀ (pt (g.t α))
  have hv : v ∈ rootAnnihilator T J.val := by
    apply (mem_rootAnnihilator _ _).mpr
    intro β hb
    have hn : (⟨β, J.property hb⟩ : Δ) ≠ α := fun he => ha ((congrArg Subtype.val he) ▸ hb)
    exact (step_heights hG hi hν hK hρ g α ⟨β, J.property hb⟩).trans (ite_eq_right hn)
  have hlog : characterLog F ((𝓕).P J) x = E ⟨v, hv⟩ := by
    rw [characterLog_eq_toCharacterDual_height hG hi hν hK hρ J x, hx]
    rfl
  have hpos : 0 < realParameterPairing F ((𝓕).P J) c (characterLog F ((𝓕).P J) x) := by
    rw [hc, hlog]
    change 0 < A (E.symm (E ⟨v, hv⟩)).val
    rw [E.symm_apply_apply]
    change 0 < (∑ β : Δ, eval T β.val) (height₀ (pt (g.t α)))
    rw [LinearMap.sum_apply]
    simp only [step_heights hG hi hν hK hρ g, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    obtain ⟨_, _, _, hstep, _⟩ := localFinitenessTorusCoordinates i ν hG hi hν g.u g.t g.z
      g.isLocalFinitenessGroupData
    exact (hstep α).1
  simp only [StandardParabolicFamily.halfModulus, parameterPower, Complex.norm_exp,
    Real.exp_lt_exp, map_sub, LinearMap.sub_apply,
    complexParameterPairing_realToComplex, Complex.sub_re, Complex.ofReal_re]
  exact sub_lt_self _ hpos

omit [NumberField F] in
private theorem pair_negative {P : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
    (H : RealCharacterDual F P) (x y : ComplexCharacterParameter F P)
    (hx : (complexParameterPairing F P x H).re <
      (complexParameterPairing F P (halfModulusParameter F P) H).re)
    (hy : (complexParameterPairing F P y H).re <
      (complexParameterPairing F P (halfModulusParameter F P) H).re) :
    (complexParameterPairing F P
      (x + parameterConj F P y - (2 : ℂ) • halfModulusParameter F P) H).re < 0 := by
  simp only [map_sub, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    complexParameterPairing_parameterConj, smul_eq_mul, Complex.add_re, Complex.sub_re,
    Complex.conj_re, Complex.mul_re]
  norm_num
  linarith

include hK hρ in
/-- Two decaying labels have a mixed exponent with strictly negative real part
at the height of any step belonging to an omitted root. -/
theorem StrictStepLabel.mixed_negative (J : Idx)
    {lam lam' : ComplexCharacterParameter F ((𝓕).P J)}
    (hl : StrictStepLabel hG hi hν g J lam) (hl' : StrictStepLabel hG hi hν g J lam')
    (α : Δ) (ha : α.val ∉ J.val) : (expon J lam lam' (height₀ (pt (g.t α)))).re < 0 := by
  obtain ⟨x, hx, hx'⟩ := exists_orbitStep (𝓕) g J α ha
  have h₁ := hl α ha x hx hx'
  have h₂ := hl' α ha x hx hx'
  have hn : pt (g.t α) ∈ normOneSubgroup F G :=
    (characterLog_eq_zero_iff F G _).mp (g.isLocalFinitenessGroupData.2.2.2.2.1 α)
  have hpr := levelProjection_simpleRelativeRoots_height_of_normOne hG hi hν D hK hρ hn
  have hlog := characterLog_eq_toCharacterDual_height hG hi hν hK hρ J x
  change AdelicGroupPoints.map F ((𝓕).P J) G ((𝓕).p J) x = pt (g.t α) at hx'
  rw [hx'] at hlog
  simp only [StandardParabolicFamily.halfModulus, parameterPower, Complex.norm_exp,
    Real.exp_lt_exp, hlog] at h₁ h₂
  let _ := (𝓕).affineP J
  let _ := (𝓕).finiteTypeP J
  let v := height₀ (pt (g.t α))
  change (complexParameterPairing F ((𝓕).P J)
    (lam + parameterConj F _ lam' - (2 : ℂ) • halfModulusParameter F _)
    (toCharacterDual F i ν J.val (v - ArthurRelative.levelProjection hG hi ν D Δ v))).re < 0
  change ArthurRelative.levelProjection hG hi ν D Δ v = 0 at hpr
  rw [hpr, sub_zero]
  exact pair_negative (P := (𝓕).P J) _ lam lam' h₁ h₂

end Langlands.TraceFormula.Ordinary
