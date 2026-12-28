import Langlands.Stabilization.StandardModel.RelevantClasses

/-! Counting connected conjugacy classes inside one full conjugacy class. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.OrbitCount

open Endoscopy.Parameter Coefficient SigmaRecursion CommutingPair ConnectedTransversal

variable {n : ℕ} {A : Subgroup (ComplexGL n)} {y : ComplexGL n}

abbrev Components (A : Subgroup (ComplexGL n)) := A ⧸ Subgroup.connectedComponentOfOne A

abbrev projection (A : Subgroup (ComplexGL n)) : A →* Components A :=
  QuotientGroup.mk' (Subgroup.connectedComponentOfOne A)

def stabilizer (A : Subgroup (ComplexGL n)) (y : ComplexGL n) : full A y →* Components A :=
  (projection A).comp (Subgroup.inclusion inf_le_left)

theorem order (A : Subgroup (ComplexGL n)) : componentOrder A = (neutral A).relIndex A := by
  rw [Subgroup.relIndex,neutral,Subgroup.subgroupOf,
    Subgroup.comap_map_eq_self_of_injective A.subtype_injective]
  rfl

theorem mem (a : A) : projection A a = 1 ↔ a.val ∈ neutral A := by
  rw [show projection A a = 1 ↔ a ∈ Subgroup.connectedComponentOfOne A from
    QuotientGroup.eq_one_iff a]
  refine ⟨fun ha => ⟨a,ha,rfl⟩,?_⟩
  rintro ⟨b,hb,he⟩
  exact (show b = a from Subtype.ext he) ▸ hb

theorem factor (A : Subgroup (ComplexGL n)) (y : ComplexGL n) :
    componentOrder (cent A y) * Nat.card (stabilizer A y).range = componentOrder (full A y) := by
  have hker : (stabilizer A y).ker = (cent A y).subgroupOf (full A y) := by
    ext a
    let b := Subgroup.inclusion (show full A y ≤ A from inf_le_left) a
    change projection A b = 1 ↔ a.val ∈ cent A y
    rw [mem]
    exact ⟨fun h => ⟨h,a.property.2⟩,fun h => h.1⟩
  rw [← Subgroup.index_ker,hker,order,order,CommutingPair.connected]
  exact Subgroup.relIndex_mul_relIndex _ _ _ (neutral_le_self _) (CommutingPair.le A y)

theorem coset (a x : A) :
    x.val*y*x.val⁻¹ ∈ orbit A (a.val*y*a.val⁻¹) ↔
      ∃ h : (stabilizer A y).range, projection A x * h.val = projection A a := by
  constructor
  · rintro ⟨b,hb,h⟩
    let u : A := ⟨b,neutral_le_self _ hb⟩
    let v := x⁻¹*u*a
    have hv : v.val ∈ full A y := by
      refine ⟨v.property,Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
      change (x.val⁻¹*b*a.val)*y = y*(x.val⁻¹*b*a.val)
      calc
        _ = x.val⁻¹ * (b * (a.val*y*a.val⁻¹) * b⁻¹) * b * a.val := by group
        _ = _ := by rw [h]; group
    let w : full A y := ⟨_,hv⟩
    refine ⟨⟨stabilizer A y w,w,rfl⟩,?_⟩
    change projection A x * projection A (x⁻¹*u*a) = projection A a
    rw [map_mul,map_mul,(mem u).mpr hb,map_inv,mul_one,mul_inv_cancel_left]
  · rintro ⟨⟨_,w,rfl⟩,h⟩
    let v : A := ⟨w.val,w.property.1⟩
    have hv : v.val*y = y*v.val := Subgroup.mem_centralizer_singleton_iff.mp w.property.2
    change projection A x * projection A v = projection A a at h
    have hm : (x*v*a⁻¹).val ∈ neutral A := by
      rw [← mem,map_mul,map_mul,map_inv,h,mul_inv_cancel]
    refine ⟨_,hm,?_⟩
    change x.val*v.val*a.val⁻¹*(a.val*y*a.val⁻¹)*(x.val*v.val*a.val⁻¹)⁻¹ = _
    calc
      _ = x.val*(v.val*y)*v.val⁻¹*x.val⁻¹ := by group
      _ = _ := by rw [hv]; group

theorem count {I : Type} (x : I → A)
    (hc : ∀ a : A, ∃! i, (x i).val*y*(x i).val⁻¹ ∈ orbit A (a.val*y*a.val⁻¹)) :
    Nat.card I * componentOrder (full A y) = componentOrder A * componentOrder (cent A y) := by
  let f (p : I × (stabilizer A y).range) := projection A (x p.1) * p.2.val
  have hi : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    obtain ⟨a,ha⟩ := QuotientGroup.mk_surjective (s := Subgroup.connectedComponentOfOne A) (f (j,v))
    have he : i = j := (hc a).unique ((coset _ _).mpr ⟨u,h.trans ha.symm⟩)
      ((coset _ _).mpr ⟨v,ha.symm⟩)
    subst j
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
  have hs : Function.Surjective f := by
    intro w
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective (s := Subgroup.connectedComponentOfOne A) w
    obtain ⟨i,hi,_⟩ := hc a
    obtain ⟨u,hu⟩ := (coset _ _).mp hi
    exact ⟨(i,u),hu⟩
  have h := Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)
  rw [Nat.card_prod] at h
  change _ = componentOrder A at h
  rw [← factor,← h]
  ac_rfl

def term (A : Subgroup (ComplexGL n)) : ℝ :=
  (componentOrder A : ℝ)⁻¹ * constants (neutral A)

theorem term_conj {B : Subgroup (ComplexGL n)} {a} (h : SigmaUnionReduction.Carries A B a) :
    term A = term B := by
  unfold term
  rw [EllipticIndependence.order h,EllipticIndependence.sigma_conj support
    ComponentTransversal.quotient (EllipticIndependence.carries_neutral h)]

theorem term_eq (a : A) (y : ComplexGL n) :
    term (cent A (a.val*y*a.val⁻¹)) = term (cent A y) := by
  apply Eq.symm
  apply term_conj (a := a.val)
  have h : SigmaUnionReduction.Carries A A a.val := by
    intro z
    refine ⟨fun hz => A.mul_mem (A.mul_mem a.property hz) (A.inv_mem a.property),fun hz => ?_⟩
    simpa [mul_assoc] using A.mul_mem (A.mul_mem (A.inv_mem a.property) hz) a.property
  intro z
  change z ∈ neutral A ∧ z ∈ Subgroup.centralizer {y} ↔
    a.val*z*a.val⁻¹ ∈ neutral A ∧ a.val*z*a.val⁻¹ ∈ Subgroup.centralizer {a.val*y*a.val⁻¹}
  rw [← EllipticIndependence.carries_neutral h z]
  simp only [Subgroup.mem_centralizer_singleton_iff,mul_assoc,inv_mul_cancel_left,
    mul_right_inj]
  exact and_congr_right fun _ => by rw [← mul_assoc,← mul_assoc,mul_left_inj]

theorem weight (ha : Algebraic A) {I : Type} [Fintype I] (x : I → A)
    (hc : ∀ a : A, ∃! i, (x i).val*y*(x i).val⁻¹ ∈ orbit A (a.val*y*a.val⁻¹)) :
    (componentOrder A : ℝ)⁻¹ * (∑ i, term (cent A ((x i).val*y*(x i).val⁻¹))) =
      term (full A y) := by
  have h : (Fintype.card I : ℝ) * componentOrder (full A y) =
      (componentOrder A : ℝ) * componentOrder (cent A y) := by
    exact_mod_cast (show Fintype.card I * componentOrder (full A y) =
      componentOrder A * componentOrder (cent A y) by
        simpa only [Nat.card_eq_fintype_card] using count x hc)
  have hA : (componentOrder A : ℝ) ≠ 0 := by exact_mod_cast FiniteComponents.order_ne_zero ha
  have hB : (componentOrder (full A y) : ℝ) ≠ 0 := by
    exact_mod_cast FiniteComponents.order_ne_zero (algebraic ha y)
  have hC : (componentOrder (cent A y) : ℝ) ≠ 0 := by
    exact_mod_cast FiniteComponents.order_ne_zero (ComponentCentralizer.algebraic ha y)
  simp only [term_eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold term
  rw [CommutingPair.connected]
  field_simp
  linear_combination constants (neutral (cent A y)) * h

end Langlands.Stabilization.StandardModel.OrbitCount
