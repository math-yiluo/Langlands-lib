import Langlands.TraceFormula.Ordinary.OutsideSplitRealization
import Langlands.TraceFormula.Ordinary.MainTerm
import Langlands.TraceFormula.Ordinary.ScalarCenter
import Langlands.TraceFormula.Ordinary.RadiusSelection
import Langlands.GroupScheme.Torus.SplitReductiveProof

/-! # The Hecke character of an irreducible in the discrete split torus spectrum -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Classical
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.GroupScheme.splitTorus

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual

variable (K : Type) [Field K]

theorem reductive : IsConnectedReductive (group K) :=
  (isSplitTorus_splitTorus (S := Spec (CommRingCat.of K)) Unit).isConnectedReductive

scoped instance finiteType_group : LocallyOfFiniteType (group K).X.hom := by
  let _ : Smooth (group K).X.hom :=
    (isSplitTorus_splitTorus (S := Spec (CommRingCat.of K)) Unit).smooth
  infer_instance

variable [NumberField K]

local notation "A" => AdelicGroupPoints K (group K)
local notation "N" => normOneSubgroup K (group K)
local notation "pr" => canonicalNormOneProjection (reductive K)

theorem normOne_central : (⊤ : Subgroup N) ≤ Subgroup.center N := by
  intro z _
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply Subtype.ext
  apply (adelicCoordinate K).injective
  rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, mul_comm]

/-- Projection to the full center of the norm-one split torus. -/
def toCenter : A →* (⊤ : Subgroup N) :=
  (pr).codRestrict ⊤ (fun _ => Subgroup.mem_top _)

theorem continuous_toCenter : Continuous (toCenter K) := by
  apply Continuous.subtype_mk
  exact (intrinsicNormOneDecomposition K (group K) (reductive K)).symm.continuous.snd

variable {K} (π : UnitaryClass.{0,0} (normOneSubgroup K (group K)))

/-- Extend the scalar character by the canonical projection and take the
split coordinate on the full idele group. -/
def ideleCharacter : Ideles K →ₜ* ℂˣ where
  toMonoidHom := Circle.toUnits.comp ((π.centralCharacter (normOne_central K)).comp
    ((toCenter K).comp (adelicCoordinate K).symm.toMulEquiv.toMonoidHom))
  continuous_toFun := by
    have hc : Continuous Circle.toUnits := by
      apply Continuous.of_coeHom_comp
      exact continuous_subtype_val
    exact hc.comp ((π.continuous_centralCharacter (normOne_central K)).comp
      ((continuous_toCenter K).comp (adelicCoordinate K).symm.continuous))

theorem ideleCharacter_apply (g : A) :
    (ideleCharacter π (adelicCoordinate K g) : ℂ) =
      (π.centralCharacter (normOne_central K) (toCenter K g) : ℂ) := by
  change (π.centralCharacter _ (toCenter K ((adelicCoordinate K).symm (adelicCoordinate K g))) : ℂ) = _
  rw [ContinuousMulEquiv.symm_apply_apply]

theorem scalar_action (g : A) (x : π.model.P.space) :
    π.model.inflated (reductive K) g x.val =
      (ideleCharacter π (adelicCoordinate K g) : ℂ) • x.val := by
  rw [ideleCharacter_apply]
  exact congrArg Subtype.val (π.has_centralCharacter (normOne_central K) (toCenter K g) x)

variable (hπ : π ∈ Set.range (mainTerm (reductive K)).classOf)

include hπ in
theorem ideleCharacter_trivial (a : Kˣ) :
    ideleCharacter π (diagonalUnits K a) = 1 := by
  let q : RationalGroupPoints K (group K) :=
    (algebraPointsEquiv (R := CommRingCat.of K) Unit K).symm (fun _ => a)
  have he : adelicCoordinate K (rational K (group K) q) = diagonalUnits K a := by
    rw [rational_coord, show algebraPointsEquiv (R := CommRingCat.of K) Unit K q =
      (fun _ => a) from MulEquiv.apply_symm_apply _ _]
  apply Units.ext
  rw [← he, ideleCharacter_apply, Units.val_one]
  apply Circle.coe_eq_one.mpr
  obtain ⟨i, rfl⟩ := hπ
  let M := (mainTerm (reductive K)).model i
  have hm := (UnitaryClass.ofModel_hasCharacter M _).mp
    ((UnitaryClass.ofModel M).has_centralCharacter (normOne_central K))
  apply M.character_eq_one hm
  apply mainTerm.central_rational (reductive K) _ (normOne_central K (Subgroup.mem_top _))
  refine ⟨q, ?_⟩
  exact (canonicalNormOneProjection_coe (reductive K) (rationalNormOne K (group K) q)).symm

/-- The unitarily normalized Hecke character of a discrete summand. -/
def discreteCharacter : HeckeCharacter K :=
  HeckeCharacter.ofIdeleCharacter (ideleCharacter π) (ideleCharacter_trivial π hπ)

theorem discreteCharacter_unitary : (discreteCharacter π hπ).IsUnitary := by
  intro a
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (principalIdeles K) a
  obtain ⟨g, rfl⟩ := (adelicCoordinate K).surjective x
  change ‖(ideleCharacter π (adelicCoordinate K g) : ℂ)‖ = 1
  rw [ideleCharacter_apply, Circle.norm_coe]

theorem discreteCharacter_action (g : A) (x : π.model.P.space) :
    π.model.inflated (reductive K) g x.val = onAdeles (discreteCharacter π hπ) g • x.val :=
  scalar_action π g x

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
