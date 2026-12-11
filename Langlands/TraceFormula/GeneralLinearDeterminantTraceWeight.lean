import Langlands.Automorphic.FiniteGrowthDeterminantMultiplier
import Langlands.Global.AdelicSiegelNormOne
import Langlands.Global.HeckeCharacterNormKernel
import Langlands.GroupScheme.Rational.GeneralLinearCharacterAdapters
import Langlands.TraceFormula.GroupSchemeCuspidalCharacterMultiplier

/-! # The determinant character on the general-linear trace quotient -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Metric
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.GroupScheme.GeneralLinear
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)

set_option hygiene false in
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
set_option hygiene false in
local notation "A" => AdelicGroupPoints F G
set_option hygiene false in
local notation "eGL" => GeneralLinearGroupPoints.adelicHomeomorph F n

local instance determinantTraceWeightAffine : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance determinantTraceWeightSmooth : Smooth (G).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

variable (χ : HeckeCharacter F) (hχ : χ.HasFiniteOrder)

/-- The determinant pullback of a finite-order Hecke character, with values in the unit circle. -/
def adelicUnitaryDeterminant : A →ₜ* Circle where
  toFun g := ⟨(χ.adelicDeterminant n (eGL g) : ℂ),
    mem_sphere_zero_iff_norm.mpr (hχ.norm_adelicDeterminant n (eGL g))⟩
  map_one' := Circle.ext (by simp only [map_one, Units.val_one, Circle.coe_one])
  map_mul' g h := Circle.ext (by
    change (χ.adelicDeterminant n (eGL (g * h)) : ℂ) =
      (χ.adelicDeterminant n (eGL g) : ℂ) * (χ.adelicDeterminant n (eGL h) : ℂ)
    rw [map_mul, map_mul, Units.val_mul])
  continuous_toFun := ((Units.continuous_val.comp (χ.adelicDeterminant n).continuous).comp
    (eGL).continuous).subtype_mk _

@[simp] theorem adelicUnitaryDeterminant_coe (g : A) :
    (adelicUnitaryDeterminant F n χ hχ g : ℂ) = (χ.adelicDeterminant n (eGL g) : ℂ) :=
  rfl

local notation "ω" => adelicUnitaryDeterminant F n χ hχ

private theorem determinant_eq_characterUnits (g : A) :
    AdelicGL.determinant F n (eGL g) =
      characterUnits F G (GroupScheme.GeneralLinear.determinantCharacter
        (Fin n) (CommRingCat.of F)).toMul (CommAlgCat.of F (Adeles F)) g := by
  let d := (GroupScheme.GeneralLinear.determinantCharacter (Fin n) (CommRingCat.of F)).toMul
  let R := CommAlgCat.of F (Adeles F)
  let e := GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F) R
  change Matrix.GeneralLinearGroup.det (e g) = characterUnits F G d R g
  have h := characterOnAffineMatrices_apply d R (e g)
  rw [MulEquiv.symm_apply_apply, characterOnAffineMatrices_determinantCharacter] at h
  exact h

variable (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)

local notation "Γ" => positiveRationalSubgroup F G T i
local notation "Q" => PositiveRationalQuotient F G T i
local notation "μQ" => positiveRationalQuotientHaarMeasure F G T i

include e in
/-- The determinant weight kills principal points and the intrinsic positive torus. -/
theorem adelicUnitaryDeterminant_trivial_positiveRational :
    ∀ g ∈ Γ, ω g = 1 := by
  change Γ ≤ (ω).toMonoidHom.ker
  rw [positiveRationalSubgroup]
  apply sup_le
  · rintro _ ⟨a, ha, rfl⟩
    change ω (positivePointMap F G T i ⟨a, ha⟩) = 1
    let log := positiveLogEquiv F T I e
    let : PathConnectedSpace (RealCharacterDual F T.toGrp) :=
      IsTopologicalAddGroup.pathConnectedSpace
    let : ConnectedSpace (Multiplicative (RealCharacterDual F T.toGrp)) :=
      Function.Surjective.connectedSpace Multiplicative.ofAdd.surjective continuous_ofAdd
    let : ConnectedSpace (intrinsicSubgroup F T) :=
      Function.Surjective.connectedSpace log.symm.surjective log.symm.continuous
    apply Circle.ext
    simp only [adelicUnitaryDeterminant_coe, Circle.coe_one]
    have hloc := (hχ.isLocallyConstant_determinant n).comp_continuous
      ((eGL).continuous.comp (positivePointMap F G T i).continuous)
    refine (hloc.apply_eq_of_preconnectedSpace ⟨a, ha⟩ 1).trans ?_
    change (χ.adelicDeterminant n (eGL (positivePointMap F G T i 1)) : ℂ) = 1
    rw [map_one, map_one, map_one, Units.val_one]
  · rintro _ ⟨q, rfl⟩
    change ω (rational F G q) = 1
    apply Circle.ext
    rw [adelicUnitaryDeterminant_coe, GeneralLinearGroupPoints.adelicHomeomorph_rational,
      HeckeCharacter.adelicDeterminant_rational, Units.val_one, Circle.coe_one]

variable (hPD : ParabolicDynamicStatement.{u})

local notation "hG" => isConnectedReductive_generalLinear F (Fin n)
local notation "U" P => AdelicSubgroupPoints.adelicPoints F G (properRationalParabolicRadicals hPD hG P)

/-- The algebraic determinant kills the canonical adelic radicals of proper rational parabolics. -/
theorem adelicUnitaryDeterminant_trivial_radical
    (P : ProperRationalParabolic G) (a : U P) : ω (a : A) = 1 := by
  obtain ⟨P₀, U₀, p, r, -, -, hr, hRange⟩ := rationalParabolicRadical_spec hPD hG P.val
  have ha := a.property
  change a.val ∈ AdelicSubgroupPoints.adelicPoints F G (rationalParabolicRadical hPD hG P.val) at ha
  rw [← hRange] at ha
  obtain ⟨x, hx⟩ := SubgroupFunctor.mem_range.mp ha
  change AdelicGroupPoints.map F U₀ G (r ≫ p) x = a.val at hx
  let d := (GroupScheme.GeneralLinear.determinantCharacter (Fin n) (CommRingCat.of F)).toMul
  let R := CommAlgCat.of F (Adeles F)
  have hDet : AdelicGL.determinant F n (eGL a.val) = 1 := calc
    _ = characterUnits F G d R a.val := determinant_eq_characterUnits F n a.val
    _ = characterUnits F U₀ ((r ≫ p) ≫ d) R x := by rw [characterUnits_comp, ← hx]; rfl
    _ = 1 := by
      rw [charactersTrivialAlong_of_isUnipotent F U₀ G (r ≫ p) hr.isUnipotent d, characterUnits_one]
  apply Circle.ext
  change (χ.onIdeles (AdelicGL.determinant F n (eGL a.val)) : ℂ) = 1
  rw [hDet, map_one, Units.val_one]

variable (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (hc : IsCentral i)

local notation "hΓ" => adelicUnitaryDeterminant_trivial_positiveRational F n χ hχ T i I e

/-- The actual determinant weight admits the quotient function and multiplier used in
the trace comparison and is trivial on the adelic radicals used in the cuspidal expansion. -/
def GeneralLinearDeterminantTraceWeightStatement : Prop :=
  have := ‹(characterRestrict i).range.FiniteIndex›;
  (∀ g ∈ Γ, ω g = 1) ∧ (∀ (P : ProperRationalParabolic G) (a : U P), ω (a : A) = 1) ∧
    ∃ (ωQ : Q → ℂ) (M : Lp ℂ 2 μQ →L[ℂ] Lp ℂ 2 μQ),
      (∀ g : A, ωQ (LeftCosetSpace.mk Γ g) = (ω g : ℂ)) ∧
      ∀ φ : Lp ℂ 2 μQ, (M φ : Q → ℂ) =ᵐ[μQ] fun q => ωQ q * φ q

include hi e hc in
theorem generalLinearDeterminantTraceWeight :
    GeneralLinearDeterminantTraceWeightStatement F n χ hχ T i hPD := by
  let : BorelSpace Q := positiveRationalQuotient_borelSpace F G T i hi I e hc
  let M := positiveQuotientCharacterMultiplier F G T i hi I e hc (ω).toMonoidHom hΓ (ω).continuous
  exact ⟨hΓ, adelicUnitaryDeterminant_trivial_radical F n χ hχ hPD,
    fun q => (quotientUnitaryWeight Γ (ω).toMonoidHom hΓ q : ℂ),
    M.toContinuousLinearEquiv.toContinuousLinearMap, fun _ => rfl,
    quotientCharacterMultiplier_coeFn Γ (ω).toMonoidHom hΓ μQ (ω).continuous⟩

variable {E : Type v} [Field E] [NumberField E] [Algebra F E]

include hi e hc in
/-- A norm-kernel character provides the determinant-weight data at any extension universe. -/
theorem generalLinearNormKernelDeterminantTraceWeight (hNorm : χ.HasNormKernel E) :
    GeneralLinearDeterminantTraceWeightStatement F n χ hNorm.hasFiniteOrder T i hPD :=
  generalLinearDeterminantTraceWeight F n χ hNorm.hasFiniteOrder T i I e hPD hi hc

end Langlands.TraceFormula
