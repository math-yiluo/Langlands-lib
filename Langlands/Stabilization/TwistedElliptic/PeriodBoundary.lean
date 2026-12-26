import Langlands.Stabilization.TwistedElliptic.CentralLift

/-! # The boundary of character restriction in dual torus coordinates -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic

open Coefficient Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic CentralDifference

universe u v

set_option autoImplicit false

attribute [local instance] connectedComponent_normal

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Coordinates in the Lie algebra of the dual torus modulo the periods of
the moving torus. The exponential still maps into the full dual torus.
The subgroups denote the Galois fixed part, the moving torus and the
image of the Lie algebra of the fixed ambient centre. -/
structure TorusPeriods (r : X →+ Y) (D : EndoscopicDatum L a)
    (E : Type v) [AddCommGroup E] where
  exp : E →+ Additive (ComplexGL L.n)
  fixed : AddSubgroup E
  moving : AddSubgroup E
  split : AddSubgroup E
  split_fixed : split ≤ fixed
  exp_split : ∀ t, t ∈ neutral (fixedG L) ↔ ∃ e ∈ split, (exp e).toMul = t
  chars : Y →+ E
  faithful : Function.Injective chars
  characters : chars.range = (exp.ker ⊓ fixed) ⊓ (moving ⊔ split)
  restriction : (chars.comp r).range = exp.ker ⊓ split
  lifts : Additive (centralLifts D) →+ E
  exp_lifts : ∀ z, (exp (lifts z)).toMul =
    D.s * z.toMul.val * D.s⁻¹ * z.toMul.val⁻¹
  lifts_zero : ∀ z, lifts z = 0 ↔ z.toMul.val ∈ D.dual
  image : ∀ e, e ∈ lifts.range ↔
    e ∈ moving ⊓ fixed ∧ (exp e).toMul ∈ center L.toMatrixLGroup
  split_image : ∀ e, e ∈ moving ⊓ split ↔
    ∃ z : Additive (centralLifts D), z.toMul.val ∈ neutral (fixedG L) ∧ lifts z = e

namespace TorusPeriods

variable {r : X →+ Y} {D : EndoscopicDatum L a} {E : Type v} [AddCommGroup E]
  (P : TorusPeriods r D E)

theorem char_mem (y : Y) :
    P.chars y ∈ (P.exp.ker ⊓ P.fixed) ⊓ (P.moving ⊔ P.split) := by
  rw [← P.characters]
  exact ⟨y, rfl⟩

theorem split_iff (y : Y) : P.chars y ∈ P.split ↔ y ∈ r.range := by
  constructor
  · intro hy
    have h : P.chars y ∈ (P.chars.comp r).range := by
      rw [P.restriction]
      exact ⟨(P.char_mem y).1.1, hy⟩
    obtain ⟨x, hx⟩ := h
    exact ⟨x, P.faithful hx⟩
  · rintro ⟨x, rfl⟩
    have h : P.chars (r x) ∈ (P.chars.comp r).range := ⟨x, rfl⟩
    rw [P.restriction] at h
    exact h.2

private theorem exp_split_iff (e : E) :
    (P.exp e).toMul ∈ neutral (fixedG L) ↔ e ∈ P.exp.ker ⊔ P.split := by
  rw [P.exp_split, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨s, hs, he⟩
    refine ⟨e - s, ?_, s, hs, sub_add_cancel _ _⟩
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    exact congrArg Additive.ofMul he.symm
  · rintro ⟨k, hk, s, hs, rfl⟩
    rw [map_add, AddMonoidHom.mem_ker.mp hk, zero_add]
    exact ⟨s, hs, rfl⟩

private theorem exp_central {e : E} (he : e ∈ P.exp.ker ⊔ P.split) :
    (P.exp e).toMul ∈ center L.toMatrixLGroup := by
  obtain ⟨t, _, ht⟩ := (P.exp_split_iff e).mpr he
  rw [← ht]
  refine ⟨t.property.1, Subgroup.mem_centralizer_iff.mpr fun g hg => ?_⟩
  exact congrArg Prod.fst (Subgroup.mem_centralizer_iff.mp t.property.2 (g, 1) hg)

theorem exists_lift (y : Y) :
    ∃ z, P.chars y - P.lifts z ∈ P.split := by
  obtain ⟨⟨hk, hf⟩, hm⟩ := P.char_mem y
  obtain ⟨m, hm, s, hs, he⟩ := AddSubgroup.mem_sup.mp hm
  have he' : m = P.chars y - s := eq_sub_iff_add_eq.mpr he
  have h : m ∈ P.lifts.range := by
    apply (P.image m).mpr
    refine ⟨⟨hm, he'.symm ▸ P.fixed.sub_mem hf (P.split_fixed hs)⟩, P.exp_central ?_⟩
    rw [he', sub_eq_add_neg]
    exact AddSubgroup.add_mem_sup hk (P.split.neg_mem hs)
  obtain ⟨z, rfl⟩ := h
  refine ⟨z, ?_⟩
  rw [← he, add_sub_cancel_left]
  exact hs

theorem mem_projection_ker (z : Additive (centralLifts D)) :
    liftClass D z ∈ (projection D).ker ↔ P.lifts z ∈ P.exp.ker ⊔ P.split := by
  rw [← P.exp_split_iff, P.exp_lifts]
  exact mem_ker_projection_iff D z.toMul

theorem exists_char (z : Additive (centralLifts D)) (hz : liftClass D z ∈ (projection D).ker) :
    ∃ y, P.chars y - P.lifts z ∈ P.split := by
  obtain ⟨k, hk, s, hs, he⟩ := AddSubgroup.mem_sup.mp ((P.mem_projection_ker z).mp hz)
  obtain ⟨⟨hm, hf⟩, _⟩ := (P.image _).mp ⟨z, rfl⟩
  have he' : k = P.lifts z - s := eq_sub_iff_add_eq.mpr he
  have h : k ∈ P.chars.range := by
    rw [P.characters]
    refine ⟨⟨hk, he'.symm ▸ P.fixed.sub_mem hf (P.split_fixed hs)⟩, ?_⟩
    rw [he', sub_eq_add_neg]
    exact AddSubgroup.add_mem_sup hm (P.split.neg_mem hs)
  obtain ⟨y, rfl⟩ := h
  refine ⟨y, ?_⟩
  rw [← he, sub_add_eq_sub_sub, sub_self, zero_sub]
  exact P.split.neg_mem hs

variable {F : Type} [Field F] [NumberField F] (A : GlobalData F D)
  (hL : L.toMatrixLGroup.IsReductiveModel) (hT : HasDiagonalCartan D.dual)

include A hL hT

theorem lift_zero_iff (z : Additive (centralLifts D)) :
    liftClass D z = 0 ↔ P.lifts z ∈ P.split := by
  change liftClass D (Additive.ofMul z.toMul) = 0 ↔ _
  rw [liftClass_eq_zero_iff A hL hT]
  have hm := ((P.image _).mp ⟨z, rfl⟩).1.1
  constructor
  · rintro ⟨n, hn, hz⟩
    have hn' : n ∈ centralLifts D := by
      obtain ⟨t, _, rfl⟩ := hn
      exact fixed_le_lifts A hL hT t.property
    let w := Additive.ofMul (⟨n, hn'⟩ : centralLifts D)
    have he := (P.lifts_zero (z - w)).mpr hz
    rw [map_sub, sub_eq_zero] at he
    exact ((P.split_image _).mpr ⟨w, hn, he.symm⟩).2
  · intro hz
    obtain ⟨w, hw, he⟩ := (P.split_image _).mp ⟨hm, hz⟩
    refine ⟨w.toMul.val, hw, (P.lifts_zero (z - w)).mp ?_⟩
    rw [map_sub, he, sub_self]

theorem lift_eq (y : Y) {z w : Additive (centralLifts D)}
    (hz : P.chars y - P.lifts z ∈ P.split) (hw : P.chars y - P.lifts w ∈ P.split) :
    liftClass D z = liftClass D w := by
  rw [← sub_eq_zero, ← map_sub, P.lift_zero_iff A hL hT, map_sub]
  simpa only [sub_sub_sub_cancel_left] using P.split.sub_mem hw hz

/-- The component represented by the moving part of the period of a character. -/
def connecting (A : GlobalData F D) (hL : L.toMatrixLGroup.IsReductiveModel)
    (hT : HasDiagonalCartan D.dual) : Y →+ CentralComponents (centralQuotient D) where
  toFun y := liftClass D (P.exists_lift y).choose
  map_zero' := by
    apply (P.lift_zero_iff A hL hT _).mpr
    let z := (P.exists_lift 0).choose
    have h : P.chars 0 - P.lifts z ∈ P.split := (P.exists_lift 0).choose_spec
    rwa [map_zero, zero_sub, AddSubgroup.neg_mem_iff] at h
  map_add' y w := by
    rw [← map_add]
    apply P.lift_eq A hL hT _ (P.exists_lift _).choose_spec
    rw [map_add, map_add, add_sub_add_comm]
    exact P.split.add_mem (P.exists_lift y).choose_spec (P.exists_lift w).choose_spec

theorem connecting_eq (y : Y) (z : Additive (centralLifts D))
    (h : P.chars y - P.lifts z ∈ P.split) :
    P.connecting A hL hT y = liftClass D z :=
  P.lift_eq A hL hT y (P.exists_lift y).choose_spec h

theorem connecting_ker : (P.connecting A hL hT).ker = r.range := by
  ext y
  rw [AddMonoidHom.mem_ker, ← P.split_iff]
  let z := (P.exists_lift y).choose
  have h : P.chars y - P.lifts z ∈ P.split := (P.exists_lift y).choose_spec
  rw [P.connecting_eq A hL hT y z h, P.lift_zero_iff A hL hT]
  constructor
  · intro hz
    simpa only [sub_add_cancel] using P.split.add_mem h hz
  · intro hy
    simpa only [sub_sub_cancel] using P.split.sub_mem hy h

theorem connecting_range : (P.connecting A hL hT).range = (projection D).ker := by
  ext c
  constructor
  · rintro ⟨y, rfl⟩
    let z := (P.exists_lift y).choose
    have h : P.chars y - P.lifts z ∈ P.split := (P.exists_lift y).choose_spec
    rw [P.connecting_eq A hL hT y z h, P.mem_projection_ker]
    exact AddSubgroup.mem_sup.mpr
      ⟨_, (P.char_mem y).1.1, _, P.split.neg_mem h, by abel⟩
  · intro hc
    obtain ⟨z, rfl⟩ := liftClass_surjective D c
    obtain ⟨y, hy⟩ := P.exists_char z hc
    exact ⟨y, P.connecting_eq A hL hT y z hy⟩

/-- The boundary on the cokernel of restriction. -/
def boundary (A : GlobalData F D) (hL : L.toMatrixLGroup.IsReductiveModel)
    (hT : HasDiagonalCartan D.dual) :
    (Y ⧸ r.range) →+ CentralComponents (centralQuotient D) :=
  QuotientAddGroup.lift r.range (P.connecting A hL hT) (P.connecting_ker A hL hT).symm.le

theorem boundary_injective : Function.Injective (P.boundary A hL hT) :=
  (QuotientAddGroup.injective_lift_iff _ _ _).mpr (P.connecting_ker A hL hT).symm

theorem exactness : (P.boundary A hL hT).range = (projection D).ker := by
  rw [← P.connecting_range A hL hT]
  ext c
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨QuotientAddGroup.mk y, rfl⟩

end TorusPeriods

end Langlands.Stabilization.TwistedElliptic
