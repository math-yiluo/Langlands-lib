import Langlands.Stabilization.StandardModel.OrbitCount

/-! Simultaneous conjugacy of two commuting elements in prescribed components. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.CommutingPair

open Endoscopy.Parameter Coefficient SigmaRecursion EllipticIndependence
  ConnectedTransversal SigmaUnionReduction

variable {n : ℕ} {G A B : Subgroup (ComplexGL n)} {a r u s t : ComplexGL n}

def sectionAt (G : Subgroup (ComplexGL n)) (s u : ComplexGL n) : Set (ComplexGL n) :=
  {t | t ∈ full G s ∧ t ∈ Component G u}

theorem union_section (G : Subgroup (ComplexGL n)) (s u) :
    ComponentUnion (full G s) (sectionAt G s u) := by
  refine ⟨fun _ h => h.1,?_⟩
  intro x hx y hy
  refine ⟨mem_group hx.1 hy,?_⟩
  rw [← SigmaUnionReduction.same.mpr hx.2]
  exact InfiniteCenter.neutral_mono (show full G s ≤ G from inf_le_left)
    (show y*x⁻¹ ∈ neutral (full G s) from hy)

theorem conj_component (hu : u ∈ G) (ht : t ∈ Component G u) (ha : a ∈ neutral G) :
    a*t*a⁻¹ ∈ Component G u := by
  have h := right_mul (mem_group hu ht) ((neutral G).inv_mem ha)
  rw [← SigmaUnionReduction.same.mpr ht,← h]
  exact SigmaUnionReduction.same.mp (by
    rw [mul_assoc]
    apply SigmaUnionReduction.same.mpr
    change a*(t*a⁻¹)*(t*a⁻¹)⁻¹ ∈ neutral G
    rwa [mul_inv_cancel_right])

theorem carries_inter (h : Carries A B a) (t) :
    Carries (full A t) (full B (a*t*a⁻¹)) a := by
  intro x
  simp only [full,Subgroup.mem_inf,Subgroup.mem_centralizer_singleton_iff,← h x]
  simp [mul_assoc]
  intro _
  rw [← mul_assoc,← mul_assoc,mul_left_inj]

theorem transport_ell (ha : Algebraic G) (hx : a ∈ neutral G)
    (ht : t ∈ full G s) (he : Elliptic (full G s) t) :
    Elliptic (full G (a*s*a⁻¹)) (a*t*a⁻¹) := by
  have h := carries_inter (carries_full (neutral_le_self G hx) s) t
  have hm := (carries_full (neutral_le_self G hx) s t).mp ht
  apply (ComponentCentralizer.elliptic (algebraic ha _) hm).mpr
  rw [← CommutingPair.connected]
  have hf : Finite (Subgroup.center (neutral (full (full G s) t))) := by
    rw [CommutingPair.connected]
    exact he.2
  exact Finite.of_equiv _ (Subgroup.centerCongr (transport (carries_neutral h))).toEquiv

def joint (G : Subgroup (ComplexGL n)) (s t : ComplexGL n) := full (cent G s) t

theorem joint_swap (G : Subgroup (ComplexGL n)) (s t : ComplexGL n) :
    joint G s t = joint G t s := by simp only [joint,cent,full,inf_right_comm]

abbrev Label (n : ℕ) := Set (ComplexGL n × ComplexGL n)

def label (G : Subgroup (ComplexGL n)) (s t : ComplexGL n) : Label n :=
  {p | ∃ a ∈ neutral G, a*s*a⁻¹ = p.1 ∧ a*t*a⁻¹ = p.2}

theorem self_label (G : Subgroup (ComplexGL n)) (s t) : (s,t) ∈ label G s t :=
  ⟨1,(neutral G).one_mem,by simp,by simp⟩

theorem label_eq {s' t'} : label G s' t' = label G s t ↔ (s',t') ∈ label G s t := by
  constructor
  · intro h
    rw [← h]
    exact self_label _ _ _
  · rintro ⟨a,ha,hs,ht⟩
    change a*s*a⁻¹ = s' at hs
    change a*t*a⁻¹ = t' at ht
    subst s' t'
    ext p
    constructor
    · rintro ⟨b,hb,h1,h2⟩
      exact ⟨b*a,(neutral G).mul_mem hb ha,by rw [← h1]; group,by rw [← h2]; group⟩
    · rintro ⟨b,hb,h1,h2⟩
      exact ⟨b*a⁻¹,(neutral G).mul_mem hb ((neutral G).inv_mem ha),
        by rw [← h1]; group,by rw [← h2]; group⟩

theorem fibre {t'} : label G s t' = label G s t ↔ ∃ a : cent G s, a.val*t*a.val⁻¹ = t' := by
  rw [label_eq]
  constructor
  · rintro ⟨a,ha,hs,ht⟩
    exact ⟨⟨a,ha,Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hs)⟩,ht⟩
  · rintro ⟨a,h⟩
    exact ⟨_,a.property.1,mul_inv_eq_iff_eq_mul.mpr
      (Subgroup.mem_centralizer_singleton_iff.mp a.property.2),h⟩

def flip (p : Label n) : Label n := Prod.swap ⁻¹' p

theorem involutive : Function.Involutive (flip (n := n)) := fun _ => rfl

theorem flip_label (G : Subgroup (ComplexGL n)) (s t) : flip (label G s t) = label G t s := by
  ext p
  exact ⟨fun ⟨a,ha,h1,h2⟩ => ⟨a,ha,h2,h1⟩,fun ⟨a,ha,h1,h2⟩ => ⟨a,ha,h2,h1⟩⟩

def value (G : Subgroup (ComplexGL n)) (p : Label n) : ℝ :=
  if h : p.Nonempty then OrbitCount.term (joint G h.choose.1 h.choose.2) else 0

theorem value_label (G : Subgroup (ComplexGL n)) (s t) :
    value G (label G s t) = OrbitCount.term (joint G s t) := by
  have h : (label G s t).Nonempty := ⟨_,self_label G s t⟩
  rw [value,dite_eq_left h]
  obtain ⟨a,ha,h1,h2⟩ := h.choose_spec
  rw [← h1,← h2]
  exact (OrbitCount.term_conj (carries_inter (carries_cent ha s) t)).symm

end Langlands.Stabilization.StandardModel.CommutingPair
