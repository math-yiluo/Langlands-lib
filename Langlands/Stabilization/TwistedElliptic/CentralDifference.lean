import Langlands.Stabilization.TwistedElliptic.RestrictionComparison

/-! # The dual central difference on the group of components -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic

open Coefficient Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic
open scoped Pointwise

universe u

set_option autoImplicit false

attribute [local instance] connectedComponent_normal

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)

namespace CentralDifference

private theorem central {z : ComplexGL L.n} (hz : z ∈ D.aut) :
    D.s * z * D.s⁻¹ * z⁻¹ ∈ center L.toMatrixLGroup := by
  obtain ⟨c, hc, he⟩ := hz.2.2
  have h : D.s * z * D.s⁻¹ * z⁻¹ = c⁻¹ := by
    rw [← mul_inv_eq_iff_eq_mul.mpr he]
    group
  exact h.symm ▸ (center L.toMatrixLGroup).inv_mem hc

private theorem commute {z : ComplexGL L.n} (hz : z ∈ D.aut)
    {x : ComplexGL L.n × W} (hx : x ∈ D.group) :
    x.1 * (D.s * z * D.s⁻¹ * z⁻¹) = (D.s * z * D.s⁻¹ * z⁻¹) * x.1 := by
  let i := MonoidHom.inl (ComplexGL L.n) W
  have h := Subgroup.smul_mem_pointwise_smul x (ConjAct.toConjAct (i z⁻¹)) D.group hx
  rw [show ConjAct.toConjAct (i z⁻¹) • D.group = D.group from
    (D.aut.inv_mem hz).2.1, ConjAct.toConjAct_smul, ← map_inv, inv_inv] at h
  have hs : D.s * x.1 * D.s⁻¹ = D.cocycle x.2 * x.1 := congrArg Prod.fst (D.conj x hx)
  have ht := congrArg Prod.fst (D.conj _ h)
  change D.s * (z⁻¹ * x.1 * z) * D.s⁻¹ =
    D.cocycle (1 * x.2 * 1) * (z⁻¹ * x.1 * z) at ht
  rw [one_mul, mul_one] at ht
  have ha := D.isCocycle.2.1 x.2
  have hc := Subgroup.mem_centralizer_iff.mp ha.2 _ hz.1
  have he := Subgroup.mem_centralizer_iff.mp (central D hz).2 _ ha.1
  apply mul_left_cancel (a := D.cocycle x.2)
  rw [← mul_assoc, ← mul_assoc (D.cocycle x.2), he, mul_assoc _ (D.cocycle x.2)]
  calc
    _ = D.s * z * (z⁻¹ * x.1 * z) * D.s⁻¹ * z⁻¹ := by rw [← hs]; group
    _ = _ := by
      have ht' : (z⁻¹ * x.1 * z) * D.s⁻¹ =
          D.s⁻¹ * (D.cocycle x.2 * (z⁻¹ * x.1 * z)) := by
        rw [← ht]
        group
      rw [mul_assoc (D.s * z) _ D.s⁻¹, ht', mul_assoc D.s z D.s⁻¹]
      simp only [mul_assoc, mul_inv_cancel, mul_one]
      rw [← mul_assoc z⁻¹ (D.cocycle x.2), (Commute.inv_left hc).eq, mul_assoc]

theorem mem_fixed {z : ComplexGL L.n} (hz : z ∈ D.aut) :
    D.s * z * D.s⁻¹ * z⁻¹ ∈ fixedG L := by
  have hc := central D hz
  refine ⟨hc.1, Subgroup.mem_centralizer_iff.mpr fun x hx => ?_⟩
  obtain ⟨σ, _, hσ⟩ := D.split
  obtain ⟨hy, hw⟩ := hσ x.2
  have hm : x.1 * (σ x.2).1⁻¹ ∈ L.dual := by
    have hh := L.group.mul_mem hx (L.group.inv_mem (D.le hy))
    change (x.1 * (σ x.2).1⁻¹, (1 : W)) ∈ L.group
    simpa only [hw, mul_inv_cancel] using
        (show (x.1 * (σ x.2).1⁻¹, x.2 * (σ x.2).2⁻¹) ∈ L.group from hh)
  have h := Subgroup.mem_centralizer_iff.mp hc.2 _ hm
  apply Prod.ext
  · change x.1 * (D.s * z * D.s⁻¹ * z⁻¹) = (D.s * z * D.s⁻¹ * z⁻¹) * x.1
    calc
      _ = x.1 * (σ x.2).1⁻¹ * ((σ x.2).1 * (D.s * z * D.s⁻¹ * z⁻¹)) := by group
      _ = _ := by rw [commute D hz hy, ← mul_assoc, h]; group
  · simp

/-- The difference homomorphism on all automorphisms of the datum. -/
def onAut : D.aut →* fixedG L where
  toFun z := ⟨_, mem_fixed D z.property⟩
  map_one' := Subtype.ext (by change D.s * 1 * D.s⁻¹ * 1⁻¹ = 1; group)
  map_mul' x y := by
    apply Subtype.ext
    change D.s * (x.val * y.val) * D.s⁻¹ * (x.val * y.val)⁻¹ =
      D.s * x.val * D.s⁻¹ * x.val⁻¹ * (D.s * y.val * D.s⁻¹ * y.val⁻¹)
    have h := Subgroup.mem_centralizer_iff.mp (central D y.property).2 _ x.property.1
    calc
      _ = D.s * x.val * D.s⁻¹ * (D.s * y.val * D.s⁻¹ * y.val⁻¹) * x.val⁻¹ := by group
      _ = _ := by rw [mul_assoc _ _ x.val⁻¹, (Commute.inv_left h).eq.symm]; group

theorem onAut_apply (z : D.aut) :
    (onAut D z).val = D.s * z.val * D.s⁻¹ * z.val⁻¹ := rfl

theorem continuous_onAut : Continuous (onAut D) := by
  apply Continuous.subtype_mk
  exact (((continuous_const.mul continuous_subtype_val).mul continuous_const).mul
    continuous_subtype_val.inv)

/-- The difference on the central quotient. -/
def onQuotient : centralQuotient D →* fixedG L :=
  let i := Subgroup.inclusion (show centralLifts D ≤ D.aut from inf_le_right)
  QuotientGroup.lift (centralMap D).ker ((onAut D).comp i) (by
    intro z hz
    have hd : z.val ∈ D.dual := (QuotientGroup.eq_one_iff (i z)).mp hz
    apply Subtype.ext
    change D.s * z.val * D.s⁻¹ * z.val⁻¹ = 1
    rw [D.commute_s_of_mem_dual hd, mul_inv_cancel_right, mul_inv_cancel])

theorem onQuotient_mk (z : centralLifts D) :
    (onQuotient D (QuotientGroup.mk z)).val = D.s * z.val * D.s⁻¹ * z.val⁻¹ := rfl

theorem continuous_onQuotient : Continuous (onQuotient D) := by
  apply (QuotientGroup.isQuotientMap_mk (centralMap D).ker).continuous_iff.mpr
  exact (continuous_onAut D).comp
    (continuous_subtype_val.subtype_mk (fun z : centralLifts D => z.property.2))

/-- Passing to components gives the map after the boundary of character restriction. -/
def projection : CentralComponents (centralQuotient D) →+ CentralComponents (fixedG L) :=
  (QuotientGroup.map (Subgroup.connectedComponentOfOne (centralQuotient D))
    (Subgroup.connectedComponentOfOne (fixedG L)) (onQuotient D) (by
      intro z hz
      have h := (continuous_onQuotient D).mapsTo_connectedComponent 1
        (show z ∈ connectedComponent (1 : centralQuotient D) from hz)
      change onQuotient D z ∈ connectedComponent (1 : fixedG L)
      simpa only [map_one] using h)).toAdditive

theorem projection_mk (z : centralQuotient D) :
    projection D (Additive.ofMul (QuotientGroup.mk z)) =
      Additive.ofMul (QuotientGroup.mk (onQuotient D z)) := rfl

theorem projection_eq_zero_iff (z : centralLifts D) :
    projection D (Additive.ofMul (QuotientGroup.mk (QuotientGroup.mk z : centralQuotient D))) = 0 ↔
      D.s * z.val * D.s⁻¹ * z.val⁻¹ ∈ neutral (fixedG L) := by
  let t := onQuotient D (QuotientGroup.mk z)
  change (QuotientGroup.mk t : fixedG L ⧸ Subgroup.connectedComponentOfOne (fixedG L)) = 1 ↔
    t.val ∈ neutral (fixedG L)
  rw [QuotientGroup.eq_one_iff]
  exact ⟨fun h => ⟨t, h, rfl⟩, fun ⟨y, hy, he⟩ => (Subtype.ext he : y = t) ▸ hy⟩

end CentralDifference

end Langlands.Stabilization.TwistedElliptic
