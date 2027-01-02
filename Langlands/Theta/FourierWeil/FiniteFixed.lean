import Langlands.Theta.FourierWeil.FiniteTransport
import Mathlib.FieldTheory.Finite.Basic

/-! # The Lagrangian fixed line and the Heisenberg commutant -/

noncomputable section

namespace Langlands.Theta.FourierWeil

open Langlands.Witt Langlands.HeisenbergGroup Module
open Langlands.LinearMap.BilinForm (isometryGroup)

universe u

variable {k V : Type u} [Field k] [Invertible (2 : k)] [AddCommGroup V] [Module k V]
  {η : LinearMap.BilinForm k V} {ψ : AddChar k ℂ} {L : Submodule k V}
  (ha : η.IsAlt) (hψ : ψ ≠ 1) (hL : IsLagrangian η L)

/-- Vectors fixed by the copy of `L` embedded with zero central coordinate. -/
def lagrangianFixed (ha : η.IsAlt) (ψ : AddChar k ℂ) (L : Submodule k V) :
    Submodule ℂ (lagrangianEquivariantSubmodule η ψ L) where
  carrier := {f | ∀ a ∈ L, heis ha ψ L (ofVec a) f = f}
  zero_mem' _ _ := map_zero _
  add_mem' hf hg a h := by rw [map_add, hf a h, hg a h]
  smul_mem' c _ hf a h := by rw [map_smul, hf a h]

theorem heis_lagrangian_apply (a : V) (h : a ∈ L)
    (f : lagrangianEquivariantSubmodule η ψ L) (z : V) :
    (heis ha ψ L (ofVec a) f).val z = ψ (η z a) * f.val z := by
  rw [heis_apply, ofVec_cen, ofVec_vec, AddChar.map_zero_eq_one, one_mul, add_comm z a,
    f.property a h z, ← mul_assoc, ← AddChar.map_add_eq_mul, ← two_mul, ← mul_assoc,
    mul_invOf_self, one_mul]

theorem originVector_fixed (ψ : AddChar k ℂ) : originVector ψ hL ∈ lagrangianFixed ha ψ L := by
  intro a h
  apply Subtype.ext
  funext z
  rw [heis_lagrangian_apply ha a h]
  by_cases hz : z ∈ L
  · rw [hL.pair_eq_zero hz h, AddChar.map_zero_eq_one, one_mul]
  · rw [show (originVector ψ hL).val z = 0 from
      Set.indicator_of_notMem hz (fun _ => (1 : ℂ)), mul_zero]

include hψ hL in
theorem fixed_eq_originVector (f : lagrangianEquivariantSubmodule η ψ L)
    (hf : f ∈ lagrangianFixed ha ψ L) : f = f.val 0 • originVector ψ hL := by
  apply Subtype.ext
  funext z
  change f.val z = f.val 0 * ((L : Set V).indicator (fun _ => (1 : ℂ)) z)
  by_cases hz : z ∈ L
  · have e := f.property z hz 0
    rw [add_zero, map_zero, LinearMap.zero_apply, mul_zero, AddChar.map_zero_eq_one, one_mul] at e
    rw [e, Set.indicator_of_mem hz, mul_one]
  rw [Set.indicator_of_notMem hz, mul_zero]
  by_contra hne
  apply hz
  have hχ : z ∈ charOrthogonal η ψ (L : Set V) := by
    intro a h
    apply mul_right_cancel₀ hne
    rw [← heis_lagrangian_apply ha a h, hf a h, one_mul]
  have he := (mem_charOrthogonal_submodule η hψ L).mp hχ
  rw [← hL]
  exact fun a h => ha.eq_iff.mp (he a h)

include hψ hL in
theorem lagrangianFixed_eq : lagrangianFixed ha ψ L = ℂ ∙ originVector ψ hL := by
  refine le_antisymm (fun f hf => ?_) ((Submodule.span_singleton_le_iff_mem ..).mpr
    (originVector_fixed ha hL ψ))
  exact Submodule.mem_span_singleton.mpr ⟨_, (fixed_eq_originVector ha hψ hL f hf).symm⟩

include hψ hL in
theorem lagrangianFixed_finrank : finrank ℂ (lagrangianFixed ha ψ L) = 1 := by
  rw [lagrangianFixed_eq ha hψ hL, finrank_span_singleton (originVector_ne_zero ψ hL)]

section Coordinates

variable (r : V ⧸ L → V) (hr : ∀ q, Submodule.Quotient.mk (r q) = q)

/-- Restrict to representatives for the cosets of `L`. -/
def modelCoordinates (ha : η.IsAlt) (ψ : AddChar k ℂ) (hL : IsLagrangian η L)
    (r : V ⧸ L → V) (hr : ∀ q, Submodule.Quotient.mk (r q) = q) :
    lagrangianEquivariantSubmodule η ψ L ≃ₗ[ℂ] ((V ⧸ L) → ℂ) where
  toFun f q := f.val (r q)
  invFun F := ⟨fun z => ψ (⅟2 * η (r (L.mkQ z)) z) * F (L.mkQ z), by
    intro a h z
    have hq : L.mkQ (a + z) = L.mkQ z := by rw [map_add, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr h, zero_add]
    have hz : r (L.mkQ z) - z ∈ L := (Submodule.Quotient.eq L).mp (hr _)
    have he := hL.pair_eq_zero hz h
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at he
    dsimp only
    rw [hq, map_add, he, mul_add, AddChar.map_add_eq_mul, mul_assoc]⟩
  left_inv f := by
    apply Subtype.ext
    funext z
    have hz : z - r (L.mkQ z) ∈ L := (Submodule.Quotient.eq L).mp (hr _).symm
    have he := f.property _ hz (r (L.mkQ z))
    rw [sub_add_cancel, map_sub, ha.self_eq_zero, sub_zero] at he
    exact he.symm
  right_inv F := by
    funext q
    change ψ (⅟2 * η (r (L.mkQ (r q))) (r q)) * F (L.mkQ (r q)) = F q
    rw [Submodule.mkQ_apply, hr, ha.self_eq_zero, mul_zero, AddChar.map_zero_eq_one, one_mul]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The translates of the fixed vector form the point mass basis in coset coordinates. -/
theorem modelCoordinates_translate (ψ : AddChar k ℂ) [DecidableEq (V ⧸ L)] (q : V ⧸ L) :
    modelCoordinates ha ψ hL r hr (heis ha ψ L (ofVec (-r q)) (originVector ψ hL)) =
      Pi.single q 1 := by
  funext p
  change (heis ha ψ L (ofVec (-r q)) (originVector ψ hL)).val (r p) = _
  rw [heis_apply, ofVec_cen, ofVec_vec, AddChar.map_zero_eq_one, one_mul, ← sub_eq_add_neg]
  by_cases h : p = q
  · subst p
    rw [map_neg, ha.self_eq_zero, neg_zero, mul_zero, AddChar.map_zero_eq_one, sub_self,
      originVector_zero, one_mul, Pi.single_eq_same]
  have hn : r p - r q ∉ L := fun hm => h ((hr p).symm.trans
    (((Submodule.Quotient.eq L).mpr hm).trans (hr q)))
  rw [show (originVector ψ hL).val (r p - r q) = 0 from
    Set.indicator_of_notMem hn (fun _ => (1 : ℂ)),
    mul_zero, Pi.single_eq_of_ne h]

end Coordinates

variable [Finite V]

include ha hL in
theorem model_finrank (ψ : AddChar k ℂ) :
    finrank ℂ (lagrangianEquivariantSubmodule η ψ L) = Nat.card (V ⧸ L) := by
  have : Finite (V ⧸ L) := Finite.of_surjective _ L.mkQ_surjective
  let _ := Fintype.ofFinite (V ⧸ L)
  obtain ⟨r, hr⟩ := Function.surjective_iff_hasRightInverse.mp (Submodule.Quotient.mk_surjective L)
  rw [(modelCoordinates ha ψ hL r hr).finrank_eq, finrank_pi, Nat.card_eq_fintype_card]

include ha hL in
theorem model_finrank_odd [Finite k] (ψ : AddChar k ℂ) :
    Odd (finrank ℂ (lagrangianEquivariantSubmodule η ψ L)) := by
  let _ := Fintype.ofFinite k
  have hc : ringChar k ≠ 2 := by
    intro e
    have h := CharP.cast_eq_zero k (ringChar k)
    rw [e, Nat.cast_ofNat] at h
    exact (Invertible.ne_zero (2 : k)) h
  rw [model_finrank ha hL, Module.natCard_eq_pow_finrank (K := k), Nat.card_eq_fintype_card]
  exact (Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hc)).pow

include hψ hL in
theorem heis_commutant (T : Module.End ℂ (lagrangianEquivariantSubmodule η ψ L))
    (hT : ∀ x f, T (heis ha ψ L x f) = heis ha ψ L x (T f)) :
    T = (T (originVector ψ hL)).val 0 • (1 : Module.End ℂ _) := by
  classical
  have : Finite (V ⧸ L) := Finite.of_surjective _ L.mkQ_surjective
  have hfix : T (originVector ψ hL) ∈ lagrangianFixed ha ψ L := by
    intro a h
    rw [← hT, originVector_fixed ha hL ψ a h]
  obtain ⟨r, hr⟩ := Function.surjective_iff_hasRightInverse.mp (Submodule.Quotient.mk_surjective L)
  let e := modelCoordinates ha ψ hL r hr
  apply ((Pi.basisFun ℂ (V ⧸ L)).map e.symm).ext
  intro q
  have hq : e.symm (Pi.basisFun ℂ (V ⧸ L) q) =
      heis ha ψ L (ofVec (-r q)) (originVector ψ hL) := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, Pi.basisFun_apply, modelCoordinates_translate ha hL r hr]
  rw [Basis.map_apply, hq, hT]
  conv_lhs => rw [fixed_eq_originVector ha hψ hL _ hfix, map_smul]
  rfl

theorem rotation_stable_apply (g : isometryGroup η) (hg : translate g L = L)
    (f : lagrangianEquivariantSubmodule η ψ L) (z : V) :
    (rotation ha ψ hL g f).val z = f.val (g.val.symm z) := by
  have h : ∀ (M : Submodule k V), M = L → ∀ t : lagrangianEquivariantSubmodule η ψ M,
      (fourier ha ψ hL M t).val = t.val := by
    rintro _ rfl t
    rw [fourier_self ha hL]
  rw [rotation_apply, h _ hg, transport_apply]

theorem rotation_originVector (ψ : AddChar k ℂ) (g : isometryGroup η) (hg : translate g L = L) :
    rotation ha ψ hL g (originVector ψ hL) = originVector ψ hL := by
  apply Subtype.ext
  funext z
  rw [rotation_stable_apply ha hL g hg]
  have hz : g.val.symm z ∈ L ↔ z ∈ L := by
    conv_rhs => rw [← hg]
    exact ⟨fun h => ⟨_, h, g.val.apply_symm_apply z⟩, fun ⟨x, h, he⟩ =>
      (g.val.symm_apply_eq.mpr he.symm).symm ▸ h⟩
  by_cases h : z ∈ L
  · simp only [originVector, Set.indicator_of_mem (hz.mpr h), Set.indicator_of_mem h]
  · simp only [originVector, Set.indicator_of_notMem (mt hz.mp h), Set.indicator_of_notMem h]

end Langlands.Theta.FourierWeil
