import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Valued fields with residue-trivial endomorphisms under ultraproducts -/

noncomputable section
open Filter Polynomial

namespace Langlands.Stabilization.TwistedElliptic.OrbitInertia

universe u

variable {ι : Type u} (l : Ultrafilter ι) {E : ι → Type u} [∀ i, Field (E i)]

/-- An endomorphism inducing the identity after reduction. -/
def Inertial {K : Type u} [Field K] (V : ValuationSubring K) (t : K →+* K) : Prop :=
  ∀ x : V, ∃ y : V, (y : K) = t x - x ∧ y ∈ IsLocalRing.maximalIdeal V

private theorem fieldQuotient (E : ι → Type u) [∀ i, Field (E i)] :
    ∃ (U : Type u) (_ : Field U) (π : (∀ i, E i) →+* U),
      Function.Surjective π ∧ ∀ x, π x = 0 ↔ ∀ᶠ i in l, x i = 0 := by
  let I : Ideal (∀ i, E i) :=
    { carrier := {x | ∀ᶠ i in l, x i = 0}
      zero_mem' := Eventually.of_forall fun _ => rfl
      add_mem' := fun {x y} hx hy => (show ∀ᶠ i in l, x i = 0 from hx).and
        (show ∀ᶠ i in l, y i = 0 from hy) |>.mono fun i hi => by
          change x i + y i = 0
          rw [hi.1, hi.2, zero_add]
      smul_mem' := fun a x hx => (show ∀ᶠ i in l, x i = 0 from hx).mono fun i hi => by
        change a i * x i = 0
        rw [hi, mul_zero] }
  have : I.IsMaximal := by
    refine Ideal.isMaximal_iff.mpr ⟨fun h => ?_, fun J x hIJ hx hxJ => ?_⟩
    · obtain ⟨i, hi⟩ := (show ∀ᶠ i in l, (1 : E i) = 0 from h).exists
      exact one_ne_zero hi
    · have he : ∀ᶠ i in l, x i ≠ 0 := Ultrafilter.eventually_not.mpr hx
      have hd : 1 - x⁻¹ * x ∈ I := he.mono fun i hi => by
        change 1 - (x i)⁻¹ * x i = 0
        rw [inv_mul_cancel₀ hi, sub_self]
      exact sub_add_cancel (1 : ∀ i, E i) (x⁻¹ * x) ▸
        J.add_mem (hIJ hd) (J.mul_mem_left x⁻¹ hxJ)
  let := Ideal.Quotient.field I
  exact ⟨_, inferInstance, Ideal.Quotient.mk I, Ideal.Quotient.mk_surjective,
    fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

variable {U : Type u} [Field U] (π : (∀ i, E i) →+* U) (hs : Function.Surjective π)
  (hπ : ∀ x, π x = 0 ↔ ∀ᶠ i in l, x i = 0)

include hs hπ in
private theorem closedQuotient [∀ i, IsAlgClosed (E i)] : IsAlgClosed U := by
  classical
  apply IsAlgClosed.of_exists_root
  intro p _ hp
  obtain ⟨f, rfl⟩ := Polynomial.map_surjective π hs p
  let n := (f.map π).natDegree
  have hn : 0 < n := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)
  have hc : π (f.coeff n) ≠ 0 := by
    rw [← Polynomial.coeff_map]
    exact leadingCoeff_ne_zero.mpr hp.ne_zero
  have he : ∀ᶠ i in l, f.coeff n i ≠ 0 :=
    Ultrafilter.eventually_not.mpr (mt (hπ _).mpr hc)
  let fi (i) := f.map (Pi.evalRingHom E i)
  have hex (i) (hi : f.coeff n i ≠ 0) : ∃ x, (fi i).eval x = 0 := by
    apply IsAlgClosed.exists_root
    apply ne_of_gt
    apply natDegree_pos_iff_degree_pos.mp
    apply hn.trans_le
    apply le_natDegree_of_ne_zero
    rw [show fi i = _ from rfl, Polynomial.coeff_map]
    exact hi
  let x (i) := if h : f.coeff n i ≠ 0 then (hex i h).choose else 0
  refine ⟨π x, ?_⟩
  rw [Polynomial.eval_map_apply, hπ]
  refine he.mono fun i hi => ?_
  have h : (fi i).eval ((Pi.evalRingHom E i) x) = 0 := by
    change (fi i).eval (x i) = 0
    simpa only [x, dite_eq_left hi] using (hex i hi).choose_spec
  rw [show fi i = _ from rfl, Polynomial.eval_map_apply] at h
  exact h

include hs hπ in
private theorem valuedQuotient (V : ∀ i, ValuationSubring (E i)) :
    ∃ W : ValuationSubring U, ∀ x, π x ∈ W ↔ ∀ᶠ i in l, x i ∈ V i := by
  let R : Subring (∀ i, E i) :=
    { carrier := {x | ∀ᶠ i in l, x i ∈ V i}
      zero_mem' := Eventually.of_forall fun i => (V i).zero_mem
      one_mem' := Eventually.of_forall fun i => (V i).one_mem
      add_mem' := fun {x y} hx hy => (show ∀ᶠ i in l, x i ∈ V i from hx).and
        (show ∀ᶠ i in l, y i ∈ V i from hy) |>.mono fun i hi => add_mem hi.1 hi.2
      mul_mem' := fun {x y} hx hy => (show ∀ᶠ i in l, x i ∈ V i from hx).and
        (show ∀ᶠ i in l, y i ∈ V i from hy) |>.mono fun i hi => mul_mem hi.1 hi.2
      neg_mem' := fun {x} hx => (show ∀ᶠ i in l, x i ∈ V i from hx).mono fun _ hi => neg_mem hi }
  have hm (x) : π x ∈ R.map π ↔ ∀ᶠ i in l, x i ∈ V i := by
    constructor
    · rintro ⟨y, hy, he⟩
      have hd := (hπ (y - x)).mp (by rw [map_sub, he, sub_self])
      filter_upwards [hd, show ∀ᶠ i in l, y i ∈ V i from hy] with i hi hyi
      exact sub_eq_zero.mp (show y i - x i = 0 from hi) ▸ hyi
    · exact fun h => ⟨x, h, rfl⟩
  refine ⟨ValuationSubring.ofSubring (R.map π) ?_, hm⟩
  intro u
  obtain ⟨x, rfl⟩ := hs u
  by_cases hz : π x = 0
  · exact Or.inl (hz.symm ▸ (R.map π).zero_mem)
  have he : ∀ᶠ i in l, x i ≠ 0 := Ultrafilter.eventually_not.mpr (mt (hπ _).mpr hz)
  have hinv : π (x⁻¹) = (π x)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← sub_eq_zero, ← map_one π, ← map_sub, hπ]
    exact he.mono fun i hi => sub_eq_zero.mpr (inv_mul_cancel₀ hi)
  rw [← hinv, hm, hm, ← Ultrafilter.eventually_or]
  exact Eventually.of_forall fun i => (V i).mem_or_inv_mem _

include hs hπ in
private theorem mapQuotient (t : ∀ i, E i →+* E i) :
    ∃ T : U →+* U, ∀ x, T (π x) = π (fun i => t i (x i)) := by
  let f : (∀ i, E i) →+* U := π.comp (RingHom.pi fun i => (t i).comp (Pi.evalRingHom E i))
  have h (x y) (he : π x = π y) : f x = f y := by
    have hd := (hπ (x - y)).mp (by rw [map_sub, he, sub_self])
    change π _ = π _
    rw [← sub_eq_zero, ← map_sub, hπ]
    exact hd.mono fun i hi => sub_eq_zero.mpr (congrArg (t i) (sub_eq_zero.mp
      (show x i - y i = 0 from hi)))
  let g (u) := f (hs u).choose
  have hg (x) : g (π x) = f x := h _ x (hs (π x)).choose_spec
  refine ⟨{ toFun := g
            map_zero' := by rw [← map_zero π, hg, map_zero, map_zero]
            map_one' := by rw [← map_one π, hg, map_one, map_one]
            map_add' := ?_
            map_mul' := ?_ }, hg⟩
  · intro u v
    obtain ⟨x, rfl⟩ := hs u
    obtain ⟨y, rfl⟩ := hs v
    rw [← map_mul, hg, hg, hg, map_mul]
  · intro u v
    obtain ⟨x, rfl⟩ := hs u
    obtain ⟨y, rfl⟩ := hs v
    rw [← map_add, hg, hg, hg, map_add]

/-- An ultraproduct of algebraically closed valued fields with inertia maps.
The quotient presentation makes every vanishing and integrality test explicit. -/
theorem valuedFields [∀ i, IsAlgClosed (E i)] (V : ∀ i, ValuationSubring (E i))
    (t : ∀ i, E i →+* E i) (ht : ∀ i, Inertial (V i) (t i)) :
    ∃ (A : Type u) (_ : Field A) (_ : IsAlgClosed A) (p : (∀ i, E i) →+* A)
      (W : ValuationSubring A) (T : A →+* A),
      (∀ x, p x = 0 ↔ ∀ᶠ i in l, x i = 0) ∧
      (∀ x, p x ∈ W ↔ ∀ᶠ i in l, x i ∈ V i) ∧
      (∀ x, T (p x) = p (fun i => t i (x i))) ∧ Inertial W T := by
  obtain ⟨A, hA, p, hp, hzero⟩ := fieldQuotient l E
  obtain ⟨W, hm⟩ := valuedQuotient l p hp hzero V
  obtain ⟨T, hT⟩ := mapQuotient l p hp hzero t
  refine ⟨A, hA, closedQuotient l p hp hzero, p, W, T, hzero, hm, hT, ?_⟩
  rintro ⟨a, ha⟩
  obtain ⟨x, rfl⟩ := hp a
  let y := fun i => t i (x i) - x i
  have he : ∀ᶠ i in l, ∃ z : V i, (z : E i) = y i ∧ z ∈ IsLocalRing.maximalIdeal (V i) :=
    ((hm x).mp ha).mono fun i hi => ht i ⟨x i, hi⟩
  have hy : p y ∈ W := (hm y).mpr (he.mono fun i hi => by
    obtain ⟨z, hz, -⟩ := hi
    exact hz ▸ z.property)
  refine ⟨⟨p y, hy⟩, ?_, ?_⟩
  · change p y = T (p x) - p x
    rw [hT, ← map_sub]
    rfl
  · change ¬ IsUnit (⟨p y, hy⟩ : W)
    intro hu
    obtain ⟨⟨v, hv⟩, hv'⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨w, rfl⟩ := hp v
    have heq : p y * p w = 1 := congrArg Subtype.val hv'
    have ha' := (hzero (y * w - 1)).mp (by rw [map_sub, map_one, map_mul, heq, sub_self])
    obtain ⟨i, ⟨z, hz, hzm⟩, hi, hw⟩ := (he.and (ha'.and ((hm w).mp hv))).exists
    apply (show ¬ IsUnit z from hzm)
    refine isUnit_iff_exists_inv.mpr ⟨⟨w i, hw⟩, Subtype.ext ?_⟩
    change (z : E i) * w i = 1
    rw [hz]
    exact sub_eq_zero.mp hi

end Langlands.Stabilization.TwistedElliptic.OrbitInertia
