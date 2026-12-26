import Langlands.Stabilization.TwistedElliptic.CentralDifference
import Langlands.Stabilization.Coefficient.AutomorphismsProof

/-! # Representatives for components of the central quotient -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.CentralDifference

open Coefficient Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic

universe u

set_option autoImplicit false

attribute [local instance] connectedComponent_normal

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)

/-- From a central lift to its component in the central quotient. -/
def liftClass : Additive (centralLifts D) →+ CentralComponents (centralQuotient D) :=
  ((QuotientGroup.mk' (Subgroup.connectedComponentOfOne (centralQuotient D))).comp
    (QuotientGroup.mk' (centralMap D).ker)).toAdditive

theorem liftClass_surjective : Function.Surjective (liftClass D) := by
  intro c
  obtain ⟨t, ht⟩ := QuotientGroup.mk'_surjective
    (Subgroup.connectedComponentOfOne (centralQuotient D)) c.toMul
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (centralMap D).ker t
  exact ⟨Additive.ofMul z, congrArg Additive.ofMul ht⟩

theorem mem_ker_projection_iff (z : centralLifts D) :
    liftClass D (Additive.ofMul z) ∈ (projection D).ker ↔
      D.s * z.val * D.s⁻¹ * z.val⁻¹ ∈ neutral (fixedG L) :=
  projection_eq_zero_iff D z

private theorem map_neutral (z : centralLifts D)
    (hz : liftClass D (Additive.ofMul z) = 0) :
    centralMap D z ∈ Subgroup.connectedComponentOfOne D.AutModDual := by
  let f := QuotientGroup.lift (centralMap D).ker (centralMap D) le_rfl
  have hc : Continuous f := by
    apply (QuotientGroup.isQuotientMap_mk (centralMap D).ker).continuous_iff.mpr
    exact QuotientGroup.continuous_mk.comp
      (continuous_subtype_val.subtype_mk (fun x : centralLifts D => x.property.2))
  have ht : QuotientGroup.mk z ∈ Subgroup.connectedComponentOfOne (centralQuotient D) :=
    (QuotientGroup.eq_one_iff _).mp hz
  have he := hc.mapsTo_connectedComponent 1
    (show QuotientGroup.mk z ∈ connectedComponent (1 : centralQuotient D) from ht)
  rw [map_one] at he
  exact he

variable {D} {F : Type} [Field F] [NumberField F] (A : GlobalData F D)
  (hL : L.toMatrixLGroup.IsReductiveModel) (hT : HasDiagonalCartan D.dual)

include A hL hT

theorem fixed_le_lifts : fixedG L ≤ centralLifts D := by
  intro z hz
  have h (x) (hx : x ∈ L.group) : x.1 * z = z * x.1 :=
    congrArg Prod.fst (Subgroup.mem_centralizer_iff.mp hz.2 x hx)
  have hZ : z ∈ center L.toMatrixLGroup :=
    ⟨hz.1, Subgroup.mem_centralizer_iff.mpr fun y hy => h (y, 1) hy⟩
  apply ((automorphismIndices A hL hT).1 z hZ).mpr
  intro x hx
  rw [h x (D.le hx), mul_inv_cancel_right, mul_inv_cancel]
  exact D.dual.one_mem

private theorem of_neutral (z : centralLifts D) (hz : z.val ∈ neutral (fixedG L)) :
    liftClass D (Additive.ofMul z) = 0 := by
  obtain ⟨x, hx, he⟩ := hz
  let i := Subgroup.inclusion (fixed_le_lifts A hL hT)
  have hi : Continuous i :=
    continuous_subtype_val.subtype_mk (fun t => fixed_le_lifts A hL hT t.property)
  let q := QuotientGroup.mk' (centralMap D).ker
  have hq : Continuous q := QuotientGroup.continuous_mk
  have h := (hq.comp hi).mapsTo_connectedComponent 1
    (show x ∈ connectedComponent (1 : fixedG L) from hx)
  rw [Function.comp_apply, Function.comp_apply, map_one, map_one,
    show i x = z from Subtype.ext he] at h
  exact (QuotientGroup.eq_one_iff (q z)).mpr h

/-- A lift has neutral class precisely when a fixed central element in the
identity component represents it modulo the endoscopic dual. -/
theorem liftClass_eq_zero_iff (z : centralLifts D) :
    liftClass D (Additive.ofMul z) = 0 ↔
      ∃ n ∈ neutral (fixedG L), z.val * n⁻¹ ∈ D.dual := by
  let i := Subgroup.inclusion (show centralLifts D ≤ D.aut from inf_le_right)
  have hn : neutral (fixedG L) ≤ centralLifts D := by
    rintro _ ⟨x, _, rfl⟩
    exact fixed_le_lifts A hL hT x.property
  constructor
  · intro hz
    have ha := ((automorphismIndices A hL hT).2.1 (i z)).mp (map_neutral D z hz)
    have he : i z ∈ (D.dual ⊔ neutral (fixedG L)).subgroupOf D.aut := ha
    rw [Subgroup.subgroupOf_sup D.dual_le_aut (hn.trans inf_le_right),
      Subgroup.mem_sup_of_normal_left] at he
    obtain ⟨y, hy, n, hn', h⟩ := he
    have e : y.val * n.val = z.val := congrArg Subtype.val h
    refine ⟨n.val, hn', ?_⟩
    rw [← e, mul_inv_cancel_right]
    exact hy
  · rintro ⟨n, hn', h⟩
    let x : centralLifts D := ⟨n, hn hn'⟩
    have he : z * x⁻¹ ∈ (centralMap D).ker :=
      (QuotientGroup.eq_one_iff (i (z * x⁻¹))).mpr h
    have eq : (QuotientGroup.mk z : centralQuotient D) = QuotientGroup.mk x := by
      apply mul_inv_eq_one.mp
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
      exact (QuotientGroup.eq_one_iff _).mpr he
    exact (congrArg (fun t : centralQuotient D =>
      Additive.ofMul (QuotientGroup.mk t : centralQuotient D ⧸
        Subgroup.connectedComponentOfOne (centralQuotient D))) eq).trans
          (of_neutral A hL hT x hn')

end Langlands.Stabilization.TwistedElliptic.CentralDifference
