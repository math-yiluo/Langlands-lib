import Langlands.Automorphic.GroupSchemeFullAEL2Integrated
import Langlands.TraceFormula.QuotientCharacterMultiplier

/-! # Unitary character multiplication on the full cuspidal space -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.QuotientIntegration

namespace Langlands.TraceFormula

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive G)
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)

set_option hygiene false in
local notation "Γ" => positiveRationalSubgroup F G T i
local notation "Q" => PositiveRationalQuotient F G T i
local notation "μQ" => positiveRationalQuotientHaarMeasure F G T i
set_option hygiene false in
local notation "A" => AdelicGroupPoints F G
local notation "C" => aeParabolicCuspidalFunctionSubmodule F G hPD hG T i
set_option hygiene false in
local notation "U" P => AdelicSubgroupPoints.adelicPoints F G (properRationalParabolicRadicals hPD hG P)
set_option hygiene false in
local notation "μG" => (Measure.haar : Measure (normOneSubgroup F G))

private theorem mem_aeCusp_mul_unitaryWeight (w : Q → Circle)
    (hw : ∀ (P : ProperRationalParabolic G) (n : U P) (g : normOneSubgroup F G),
      w (LeftCosetSpace.mk Γ ((n : A) * (g : A))) = w (LeftCosetSpace.mk Γ (g : A)))
    (φ : Q → ℂ) (hφ : φ ∈ C) : (fun q => (w q : ℂ) * φ q) ∈ C := by
  intro P
  obtain ⟨hconv, hzero⟩ := hφ P
  have hIntegrand (g : normOneSubgroup F G) :
      properParabolicPositivePeriodIntegrand F G hPD hG T i P
        (fun q => (w q : ℂ) * φ q) g =
        (w (LeftCosetSpace.mk Γ (g : A)) : ℂ) •
          properParabolicPositivePeriodIntegrand F G hPD hG T i P φ g := by
    funext q
    induction q using Quotient.inductionOn with
    | _ n =>
      change properParabolicPositivePeriodIntegrand F G hPD hG T i P
        (fun q => (w q : ℂ) * φ q) g (LeftCosetSpace.mk _ n) = _
      rw [Pi.smul_apply]
      change properParabolicPositivePeriodIntegrand F G hPD hG T i P
        (fun q => (w q : ℂ) * φ q) g (LeftCosetSpace.mk _ n) =
        _ • properParabolicPositivePeriodIntegrand F G hPD hG T i P φ g
          (LeftCosetSpace.mk _ n)
      simp only [properParabolicPositivePeriodIntegrand_mk, hw P n g, smul_eq_mul]
  constructor
  · filter_upwards [hconv] with g hg
    change Integrable _ _
    rw [hIntegrand]
    exact hg.smul _
  · filter_upwards [hzero] with g hg
    change properParabolicPositivePeriod F G hPD hG T i P (fun q => (w q : ℂ) * φ q) g = 0
    unfold properParabolicPositivePeriod
    rw [hIntegrand]
    simp only [Pi.smul_apply, integral_smul]
    change (w (LeftCosetSpace.mk Γ (g : A)) : ℂ) •
      properParabolicPositivePeriod F G hPD hG T i P φ g = 0
    rw [show properParabolicPositivePeriod F G hPD hG T i P φ g = 0 from hg, smul_zero]

variable (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) (hc : IsCentral i)
  (ω : A →* Circle) (hΓ : ∀ g ∈ Γ, ω g = 1) (hω : Continuous ω)
  (hU : ∀ (P : ProperRationalParabolic G) (n : U P), ω (n : A) = 1)

local notation "S" => fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc
local notation "W" => quotientUnitaryWeight Γ ω hΓ

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [(characterRestrict i).range.FiniteIndex] in
include hU in
private theorem quotientUnitaryWeight_radical_mul (P : ProperRationalParabolic G)
    (n : U P) (g : normOneSubgroup F G) :
    W (LeftCosetSpace.mk Γ ((n : A) * (g : A))) = W (LeftCosetSpace.mk Γ (g : A)) := by
  change ω ((n : A) * (g : A)) = ω (g : A)
  rw [map_mul, hU P n, one_mul]

/-- The quotient multiplier on the positive rational quotient with its canonical measure. -/
def positiveQuotientCharacterMultiplier : Lp ℂ 2 μQ ≃ₗᵢ[ℂ] Lp ℂ 2 μQ := by
  letI : BorelSpace Q := positiveRationalQuotient_borelSpace F G T i hi I e hc
  exact quotientCharacterMultiplier Γ ω hΓ μQ hω

local notation "M" => positiveQuotientCharacterMultiplier F G T i hi I e hc ω hΓ hω

/-- Character multiplication restricts to a unitary on the full AE cuspidal space. -/
def groupSchemeCuspidalCharacterMultiplier : S ≃ₗᵢ[ℂ] S := by
  letI : BorelSpace Q := positiveRationalQuotient_borelSpace F G T i hi I e hc
  let m := M
  have hw := continuous_quotientUnitaryWeight Γ ω hΓ hω
  have hRad := quotientUnitaryWeight_radical_mul F G hPD hG T i ω hΓ hU
  have hM (φ : Lp ℂ 2 μQ) (hφ : φ ∈ S) : m φ ∈ S := by
    exact (mem_aeParabolicCuspidalFunctionSubmodule_congr F G hPD hG T i hi I e hc
      (m φ) (fun q => (W q : ℂ) * φ q) (Lp.stronglyMeasurable _)
      (hw.subtype_val.stronglyMeasurable.mul (Lp.stronglyMeasurable φ))
      (quotientCharacterMultiplier_coeFn Γ ω hΓ μQ hω φ)).mpr
      (mem_aeCusp_mul_unitaryWeight F G hPD hG T i W hRad φ hφ)
  let wInv : Q → Circle := fun q => (W q)⁻¹
  have hwInv : Continuous wInv := hw.inv
  have hinv (φ : Lp ℂ 2 μQ) (hφ : φ ∈ S) : m.symm φ ∈ S := by
    have hRep : (m.symm φ : Q → ℂ) =ᵐ[μQ] fun q => (wInv q : ℂ) * φ q :=
      quotientCharacterMultiplier_symm_coeFn Γ ω hΓ μQ hω φ
    exact (mem_aeParabolicCuspidalFunctionSubmodule_congr F G hPD hG T i hi I e hc
      (m.symm φ) (fun q => (wInv q : ℂ) * φ q) (Lp.stronglyMeasurable _)
      (hwInv.subtype_val.stronglyMeasurable.mul (Lp.stronglyMeasurable φ)) hRep).mpr
      (mem_aeCusp_mul_unitaryWeight F G hPD hG T i wInv
        (fun P n g => congrArg Inv.inv (hRad P n g)) φ hφ)
  exact
    { toLinearEquiv :=
        { toLinearMap := m.toLinearMap.restrict hM
          invFun := fun φ => ⟨m.symm φ.val, hinv _ φ.property⟩
          left_inv := fun φ => Subtype.ext (m.symm_apply_apply φ.val)
          right_inv := fun φ => Subtype.ext (m.apply_symm_apply φ.val) }
      norm_map' := fun φ => m.norm_map φ.val }

local notation "M₀" => groupSchemeCuspidalCharacterMultiplier F G hPD hG T i hi I e hc ω hΓ hω hU

@[simp] theorem groupSchemeCuspidalCharacterMultiplier_val (φ : S) :
    (M₀ φ).val = M φ.val := rfl

variable [(μG).IsMulRightInvariant]

local notation "π" => fullAEL2CuspidalRightAction F G hPD hG T i hi I e hc

/-- On the full cuspidal space, positive right translation has the same covariance
with character multiplication as on the quotient L² space. -/
def GroupSchemeCuspidalCharacterMultiplierCovarianceStatement : Prop :=
  ∀ (g : A) (φ : S), π g (M₀ φ) = (ω g : ℂ) • M₀ (π g φ)

theorem groupSchemeCuspidalCharacterMultiplier_covariance :
    GroupSchemeCuspidalCharacterMultiplierCovarianceStatement F G hPD hG T i hi I e hc ω hΓ hω hU := by
  intro g φ
  let : BorelSpace Q := positiveRationalQuotient_borelSpace F G T i hi I e hc
  apply Subtype.ext
  exact quotientCharacterMultiplier_covariance Γ ω hΓ μQ hω
    (haarQuotientMeasureRightInvariant F G T i hi I e hc) g φ.val

theorem groupSchemeCuspidalCharacterMultiplier_intertwines (g : A) (φ : S) :
    M₀ (π g φ) = (↑((ω g)⁻¹ : Circle) : ℂ) • π g (M₀ φ) := by
  rw [groupSchemeCuspidalCharacterMultiplier_covariance F G hPD hG T i hi I e hc ω hΓ hω hU g φ,
    smul_smul]
  have h := congrArg (fun z : Circle => (z : ℂ)) (inv_mul_cancel (ω g))
  simp only [Circle.coe_mul, Circle.coe_one] at h
  rw [h, one_smul]

end Langlands.TraceFormula
