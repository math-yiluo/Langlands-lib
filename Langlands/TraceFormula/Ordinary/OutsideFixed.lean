import Langlands.TraceFormula.Ordinary.ProjectedTests
import Langlands.TraceFormula.Ordinary.CompactCentralLift
import Langlands.Analysis.OperatorTraceProof

/-! # Fixed vectors for the outside level of a projected test -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary

universe u v

namespace UnitaryModel

variable {H : Type u} [Group H] [TopologicalSpace H] (M : UnitaryModel.{u,v} H)

/-- The isometry on the irreducible space corresponding to a group element. -/
def actionIsometry (g : H) : M.P.space →ₗᵢ[ℂ] M.P.space where
  toFun := M.act g
  map_add' _ _ := Subtype.ext (map_add (M.ρ g) _ _)
  map_smul' c _ := Subtype.ext (map_smul (M.ρ g) c _)
  norm_map' x := M.isometry g x

theorem act_mul (g h : H) (x : M.P.space) : M.act (g * h) x = M.act g (M.act h x) := by
  apply Subtype.ext
  change M.ρ (g * h) x = M.ρ g (M.ρ h x)
  rw [map_mul]
  rfl

end UnitaryModel

namespace UnitaryClass

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  (π : UnitaryClass.{u,v} H) (dg : Measure H) [IsFiniteMeasureOnCompacts dg]
  [Measure.IsMulLeftInvariant dg] {Z : Subgroup H} (dz : Measure Z)
  [Measure.IsMulRightInvariant dz] (ζ : Z →* Circle) [MeasurableSpace (LeftQuotient Z)]
  {dq : Measure (LeftQuotient Z)}

/-- Left invariance after central projection suffices for the image of the
integrated action of the original lift to consist of fixed vectors. -/
theorem fixed_of_project_left (hZ : Z ≤ Subgroup.center H) (hπ : π.HasCharacter ζ)
    (hq : IsCompatible Z dg dz dq) (f : C_c(H, ℂ)) (k : H)
    (he : ∀ x, CentralLift.project dz ζ f (k * x) = CentralLift.project dz ζ f x)
    (v : π.model.P.space) :
    π.model.act k (π.model.integrated dg f v) = π.model.integrated dg f v := by
  let g := CentralLift.translate (Z := ⊤) ⟨k, trivial⟩ f
  have hp : CentralLift.project dz ζ g = CentralLift.project dz ζ f := by
    funext x
    rw [← he x]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    change f (k * (z.val * x)) * _ = f (z.val * (k * x)) * _
    rw [← mul_assoc, Subgroup.mem_center_iff.mp (hZ z.property) k, mul_assoc]
  have hg := π.integrated_eq_of_project_eq dg dz ζ hZ hπ hq hp
  conv_lhs => rw [← hg]
  change π.model.actionIsometry k _ = _
  rw [UnitaryModel.integrated_apply, UnitaryModel.integrated_apply,
    ← (π.model.actionIsometry k).integral_comp_comm,
    ← integral_mul_left_eq_self (μ := dg) (fun x => f x • π.model.act x v) k]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change π.model.actionIsometry k (g x • π.model.act x v) = f (k * x) • π.model.act (k * x) v
  rw [map_smul, UnitaryModel.act_mul]
  rfl

end UnitaryClass

namespace CentralDatum.Level

open scoped CategoryTheory.MonObj
open CentralFibre

attribute [local instance] CentralDatum.invariant

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {A : CentralDatum F G} (L : A.Level)

local notation "H" => normOneSubgroup F G

/-- The outside compact subgroup lies in the norm-one group. -/
def outsideInclusion : L.K →* H where
  toFun k := ⟨k.val.val, compactSubgroup_le_normOneSubgroup F G
    (L.K.map (awaySubgroup F G L.V).subtype) (L.compact.image continuous_subtype_val)
    ⟨k.val, k.property, rfl⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Unramified at the specified outside compact level. -/
def Unramified (π : UnitaryClass.{0,v} H) : Prop :=
  ∃ x : π.model.P.space, x ≠ 0 ∧ ∀ k : L.K, π.model.act (L.outsideInclusion k) x = x

theorem adelic_left (f : L.space) (k : L.K) (x : H) :
    (L.adelic f).val (ofNormOne A.Z (L.outsideInclusion k * x)) =
      (L.adelic f).val (ofNormOne A.Z x) := by
  have hk : atPlaces F G L.V k.val.val = 1 := k.val.property
  have hw : awayPart F G L.V (k.val.val * x.val) = k.val * awayPart F G L.V x.val := by
    have hm := congrArg Prod.snd ((placesDecomposition F G L.V).symm.map_mul k.val.val x.val)
    have e : awayPart F G L.V k.val.val = k.val := by
      apply Subtype.ext
      change (ofPlaces F G L.V (atPlaces F G L.V k.val.val))⁻¹ * k.val.val = k.val.val
      rw [hk, map_one, inv_one, one_mul]
    exact hm.trans (congrArg (· * awayPart F G L.V x.val) e)
  rw [adelic_apply, extend_apply, extend_apply]
  have hu := isBiInvariant_awayUnit (ζ := A.ζ.comp (awayInclusion L.V A.Z))
    (awayCenter_central L.V A.Z A.central) L.unramified k.val k.property 1 L.K.one_mem
    (awayPart F G L.V x.val)
  rw [mul_one] at hu
  simp only [ofNormOne, outsideInclusion, MonoidHom.coe_mk, OneHom.coe_mk,
    Subgroup.coe_mul, map_mul, hk, one_mul, hw, hu]

/-- Invariance is imposed on the central projection, so a lift need not
have any prescribed support or translation behaviour along the centre. -/
def LeftInvariantProjection (g : C_c(H, ℂ)) : Prop :=
  ∀ (k : L.K) (x : H),
    CentralLift.project A.dz (A.ζ.comp (inclusion A.Z)) g (L.outsideInclusion k * x) =
      CentralLift.project A.dz (A.ζ.comp (inclusion A.Z)) g x

theorem leftInvariantProjection_of_project_eq (g : C_c(H, ℂ)) (f : L.space)
    (hg : CentralFibre.project A.Z A.dz A.ζ g = (L.adelic f).val) :
    L.LeftInvariantProjection g := by
  intro k x
  rw [← project_normOne, ← project_normOne, hg]
  exact L.adelic_left f k x

theorem project_lift_left (f : L.space) (k : L.K) (x : H) :
    CentralLift.project A.dz (A.ζ.comp (inclusion A.Z)) (L.lift f).val (L.outsideInclusion k * x) =
      CentralLift.project A.dz (A.ζ.comp (inclusion A.Z)) (L.lift f).val x :=
  L.leftInvariantProjection_of_project_eq _ f (L.project_lift f) k x

variable [LocallyOfFiniteType G.X.hom]
variable (dg : Measure (normOneSubgroup F G)) [IsFiniteMeasureOnCompacts dg] [Measure.IsMulLeftInvariant dg]
variable [MeasurableSpace (LeftQuotient (kernel A.Z))] {dq : Measure (LeftQuotient (kernel A.Z))}
variable (hq : IsCompatible (kernel A.Z) dg A.dz dq)
variable (π : UnitaryClass.{0,v} (normOneSubgroup F G))
variable (hπ : π.HasCharacter (A.ζ.comp (inclusion A.Z)))

include hq hπ in
theorem fixed_of_leftInvariantProjection (g : C_c(H, ℂ)) (hg : L.LeftInvariantProjection g)
    (k : L.K) (v : π.model.P.space) :
    π.model.act (L.outsideInclusion k) (π.model.integrated dg g v) =
      π.model.integrated dg g v := by
  have hz : kernel A.Z ≤ Subgroup.center H := by
    intro z hz
    exact Subgroup.mem_center_iff.mpr fun x =>
      Subtype.ext (Subgroup.mem_center_iff.mp (A.central hz) x.val)
  exact UnitaryClass.fixed_of_project_left π dg A.dz _ hz hπ hq _ _ (hg k) v

include hq hπ in
theorem integrated_zero_of_leftInvariantProjection (g : C_c(H, ℂ))
    (hg : L.LeftInvariantProjection g) (hr : ¬ L.Unramified π) :
    π.model.integrated dg g = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  by_contra h
  exact hr ⟨_, h, fun k => L.fixed_of_leftInvariantProjection dg hq π hπ g hg k v⟩

include hq hπ in
theorem weighted_zero_of_leftInvariantProjection (g : C_c(H, ℂ))
    (hg : L.LeftInvariantProjection g) (hr : ¬ L.Unramified π)
    (T : π.model.P.space →L[ℂ] π.model.P.space) :
    operatorTrace (T ∘L π.model.integrated dg g) = 0 := by
  rw [L.integrated_zero_of_leftInvariantProjection dg hq π hπ g hg hr,
    ContinuousLinearMap.comp_zero, operatorTrace_zero]

include hq hπ in
theorem character_zero_of_leftInvariantProjection (g : C_c(H, ℂ))
    (hg : L.LeftInvariantProjection g) (hr : ¬ L.Unramified π) :
    π.character dg g = 0 := by
  rw [UnitaryClass.character, L.integrated_zero_of_leftInvariantProjection dg hq π hπ g hg hr,
    operatorTrace_zero]

include hq hπ in
theorem fixed_lift (f : L.space) (k : L.K) (v : π.model.P.space) :
    π.model.act (L.outsideInclusion k) (π.model.integrated dg (L.lift f).val v) =
      π.model.integrated dg (L.lift f).val v :=
  L.fixed_of_leftInvariantProjection dg hq π hπ _ (L.project_lift_left f) k v

include hq hπ in
theorem integrated_zero_of_ramified (f : L.space) (hr : ¬ L.Unramified π) :
    π.model.integrated dg (L.lift f).val = 0 :=
  L.integrated_zero_of_leftInvariantProjection dg hq π hπ _ (L.project_lift_left f) hr

include hq hπ in
theorem character_zero_of_ramified (f : L.space) (hr : ¬ L.Unramified π) :
    π.character dg (L.lift f).val = 0 :=
  L.character_zero_of_leftInvariantProjection dg hq π hπ _ (L.project_lift_left f) hr

include hq in
/-- Restrict a series formed from the integrated operators by any
zero-preserving functions, for instance weighted traces. -/
theorem hasSum_operators_unramified {I : Type*} (σ : I → UnitaryClass.{0,v} H)
    (hσ : ∀ i, (σ i).HasCharacter (A.ζ.comp (inclusion A.Z)))
    (g : C_c(H, ℂ)) (hg : L.LeftInvariantProjection g)
    (Φ : ∀ i, ((σ i).model.P.space →L[ℂ] (σ i).model.P.space) → ℂ) (hΦ : ∀ i, Φ i 0 = 0)
    {z : ℂ} (hz : HasSum (fun i => Φ i ((σ i).model.integrated dg g)) z) :
    HasSum (fun i : {i // L.Unramified (σ i)} =>
      Φ i.val ((σ i.val).model.integrated dg g)) z := by
  apply (hasSum_subtype_iff_of_support_subset (f := fun i =>
    Φ i ((σ i).model.integrated dg g)) (s := {i | L.Unramified (σ i)}) ?_).mpr hz
  intro i hi
  by_contra hr
  apply hi
  change Φ i ((σ i).model.integrated dg g) = 0
  rw [L.integrated_zero_of_leftInvariantProjection dg hq (σ i) (hσ i) g hg hr, hΦ]

include hq in
theorem hasSum_unramified_of_leftInvariantProjection {I : Type*}
    (σ : I → UnitaryClass.{0,v} H) (hσ : ∀ i, (σ i).HasCharacter (A.ζ.comp (inclusion A.Z)))
    (a : I → ℂ) (g : C_c(H, ℂ)) (hg : L.LeftInvariantProjection g)
    {z : ℂ} (hz : HasSum (fun i => a i * (σ i).character dg g) z) :
    HasSum (fun i : {i // L.Unramified (σ i)} => a i.val * (σ i.val).character dg g) z :=
  L.hasSum_operators_unramified dg hq σ hσ g hg (fun i T => a i * operatorTrace T)
    (fun i => by rw [operatorTrace_zero, mul_zero]) hz

include hq in
/-- A character expansion on any family with the prescribed character
restricts to the classes unramified outside the chosen places. -/
theorem hasSum_unramified {I : Type*} (σ : I → UnitaryClass.{0,v} (normOneSubgroup F G))
    (hσ : ∀ i, (σ i).HasCharacter (A.ζ.comp (inclusion A.Z))) (a : I → ℂ) (f : L.space)
    {z : ℂ} (hz : HasSum (fun i => a i * (σ i).character dg (L.lift f).val) z) :
    HasSum (fun i : {i // L.Unramified (σ i)} =>
      a i.val * (σ i.val).character dg (L.lift f).val) z :=
  L.hasSum_unramified_of_leftInvariantProjection dg hq σ hσ a _ (L.project_lift_left f) hz

end CentralDatum.Level
end Langlands.TraceFormula.Ordinary
