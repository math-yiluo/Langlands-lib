import Langlands.TraceFormula.TwoFinitePlaceSplit
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.Global.AdelicSplitCenterQuotient
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof

/-! # Separating two finite factors of the norm-one adelic group -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.PositiveRealTorus Langlands.Global.RestrictionSplitCentre

variable (F : Type) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "Gₐ" => AdelicGroupPoints F G
local notation "G₁" => normOneSubgroup F G
local notation "P" => Langlands.Global.FinitePlace F

/-- The projection removing the canonical positive factor. It fixes the norm-one group,
preserves finite coordinates and has kernel equal to the canonical positive subgroup. -/
structure CanonicalNormOneProjection where
  proj : Gₐ →ₜ* G₁
  fixes (x : G₁) : proj x.val = x
  at_finite (p : P) (x : Gₐ) : atPlace F G (.inr p) (proj x).val = atPlace F G (.inr p) x
  ker_eq : proj.toMonoidHom.ker = canonicalSubgroup F G

/-- Use the canonical split centre to normalize adelic points. -/
def canonicalNormOneProjection (hG : IsConnectedReductive G) :
    CanonicalNormOneProjection F G := by
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  have hs := isSplitComponent_canonicalComponent F G
  let I := hs.1.1.1.choose
  let : Finite I := hs.1.1.1.choose_spec.1
  let e := hs.1.1.1.choose_spec.2.some
  let := Fintype.ofFinite I
  let := canonical_finiteIndex F G hG
  let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let hc := hs.1.2
  let p := normOneProjection F G T i hi I e hc
  refine ⟨p, normOneProjection_normOne F G T i hi I e hc,
    fun v x => atPlace_normOneFactor F G T i hi I e v x, ?_⟩
  rw [canonicalSubgroup_eq_imageSubgroup F G]
  ext x
  constructor
  · intro hx
    let E := normOneDecompositionMulEquiv F G T i hi I e hc
    let z := E.symm x
    have h1 : z.2 = 1 := hx
    have hz : positivePointMap F G T i z.1 * z.2.val = x := E.apply_symm_apply x
    rw [h1, Subgroup.coe_one, mul_one] at hz
    exact ⟨z.1.val, z.1.property, hz⟩
  · rintro ⟨a, ha, hx⟩
    change p x = 1
    change positivePointMap F G T i ⟨a, ha⟩ = x at hx
    rw [← hx]
    exact normOneProjection_positivePointMap F G T i hi I e hc ⟨a, ha⟩

variable (p₁ p₂ : Langlands.Global.FinitePlace F)

local notation "L" => PlaceGroupPoints F G (Sum.inr p₁) × PlaceGroupPoints F G (Sum.inr p₂)

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- Projection from the norm-one group to the pair of local groups. -/
def normOneTwoFinitePlaceProjection : G₁ →ₜ* L :=
  (twoFinitePlaceProjection F G p₁ p₂).comp ⟨(G₁).subtype, continuous_subtype_val⟩

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The subgroup of norm-one points with both distinguished coordinates equal to identity. -/
abbrev normOneAwayTwoFinitePlaces : Subgroup G₁ :=
  (normOneTwoFinitePlaceProjection F G p₁ p₂).toMonoidHom.ker

local notation "Aₐ" => awayTwoFinitePlaces F G p₁ p₂
local notation "A₁" => normOneAwayTwoFinitePlaces F G p₁ p₂

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The norm-one away group embeds into the full away group. -/
def normOneAwayInclusion : A₁ →ₜ* Aₐ where
  toFun x := ⟨x.val.val, x.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

variable (q : CanonicalNormOneProjection F G)

private theorem twoFinitePlaceProjection_normOne (x : Gₐ) :
    normOneTwoFinitePlaceProjection F G p₁ p₂ (q.proj x) =
      twoFinitePlaceProjection F G p₁ p₂ x :=
  Prod.ext (q.at_finite p₁ x) (q.at_finite p₂ x)

/-- Norm-one projection on the away group. -/
def normOneAwayProjection : Aₐ →ₜ* A₁ where
  toFun x := ⟨q.proj x, (twoFinitePlaceProjection_normOne F G p₁ p₂ q x).trans x.property⟩
  map_one' := Subtype.ext (map_one q.proj)
  map_mul' x y := Subtype.ext (map_mul q.proj x.val y.val)
  continuous_toFun := (q.proj.continuous.comp continuous_subtype_val).subtype_mk _

theorem normOneAwayProjection_inclusion :
    Function.LeftInverse (normOneAwayProjection F G p₁ p₂ q) (normOneAwayInclusion F G p₁ p₂) :=
  fun x => Subtype.ext (q.fixes x.val)

theorem normOneAwayProjection_ker :
    (normOneAwayProjection F G p₁ p₂ q).toMonoidHom.ker = (canonicalSubgroup F G).subgroupOf Aₐ := by
  ext x
  change normOneAwayProjection F G p₁ p₂ q x = 1 ↔ x.val ∈ canonicalSubgroup F G
  rw [← q.ker_eq]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

variable (hne : p₁ ≠ p₂)

/-- Insert both finite points and remove the positive component. -/
def normOneTwoFinitePlaceInclusion : L →ₜ* G₁ :=
  q.proj.comp (twoFinitePlaceInclusion F G p₁ p₂ hne)

theorem normOneTwoFinitePlaceProjection_inclusion (x : L) :
    normOneTwoFinitePlaceProjection F G p₁ p₂ (normOneTwoFinitePlaceInclusion F G p₁ p₂ q hne x) = x :=
  (twoFinitePlaceProjection_normOne F G p₁ p₂ q (twoFinitePlaceInclusion F G p₁ p₂ hne x)).trans
    (twoFinitePlaceProjection_inclusion F G p₁ p₂ hne x)

private theorem normOneTwoFinitePlaceInclusion_commute (x : L) (y : A₁) :
    Commute (normOneTwoFinitePlaceInclusion F G p₁ p₂ q hne x) y.val := by
  have h := (twoFinitePlaceInclusion_commute F G p₁ p₂ hne x
    (normOneAwayInclusion F G p₁ p₂ y)).map q.proj
  change Commute (q.proj (twoFinitePlaceInclusion F G p₁ p₂ hne x)) (q.proj y.val.val) at h
  rw [q.fixes] at h
  exact h

/-- The norm-one group is the product of the two actual local groups and its away group. -/
def normOneTwoFinitePlaceDecomposition : (L × A₁) ≃ₜ* G₁ :=
  splitProjectionMulHomeomorph (normOneTwoFinitePlaceProjection F G p₁ p₂)
    (normOneTwoFinitePlaceInclusion F G p₁ p₂ q hne)
    (normOneTwoFinitePlaceProjection_inclusion F G p₁ p₂ q hne)
    (normOneTwoFinitePlaceInclusion_commute F G p₁ p₂ q hne)

/-- Projection to the norm-one away factor. -/
def normOneAwayFactor : G₁ →ₜ* A₁ :=
  (ContinuousMonoidHom.snd _ _).comp
    (ContinuousMonoidHom.toContinuousMonoidHom (normOneTwoFinitePlaceDecomposition F G p₁ p₂ q hne).symm)

theorem normOneAwayProjection_awayTwoFinitePlaceProjection (x : Gₐ) :
    normOneAwayProjection F G p₁ p₂ q (awayTwoFinitePlaceProjection F G p₁ p₂ hne x) =
      normOneAwayFactor F G p₁ p₂ q hne (q.proj x) := by
  apply Subtype.ext
  change q.proj ((twoFinitePlaceInclusion F G p₁ p₂ hne
    (twoFinitePlaceProjection F G p₁ p₂ x))⁻¹ * x) =
      (q.proj (twoFinitePlaceInclusion F G p₁ p₂ hne
        (normOneTwoFinitePlaceProjection F G p₁ p₂ (q.proj x))))⁻¹ * q.proj x
  rw [map_mul, map_inv, twoFinitePlaceProjection_normOne F G p₁ p₂ q]

end Langlands.TraceFormula
