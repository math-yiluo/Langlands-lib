import Langlands.Stabilization.StandardModel.PairRows

/-! Interchange of the elliptic sums in the commuting-pair argument. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.CommutingPair

open Endoscopy.Parameter Coefficient SigmaRecursion ConnectedTransversal

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {r u s t : ComplexGL n}

structure Enumeration (G : Subgroup (ComplexGL n)) (r u : ComplexGL n) where
  first : Finset (ComplexGL n)
  second : ComplexGL n → Finset (ComplexGL n)
  outer : Reps G r first
  inner : ∀ s ∈ first, EllReps (full G s) (sectionAt G s u) (second s)

theorem exists_enum (hr : Reductive G) (hg : r ∈ G) (u) : Nonempty (Enumeration G r u) := by
  obtain ⟨R,hR⟩ := reps hr hg
  have h (s) : ∃ T, s ∈ R → EllReps (full G s) (sectionAt G s u) T := by
    by_cases hs : s ∈ R
    · have hm := mem_group hg (hR.1 s hs).1
      obtain ⟨T,hT⟩ := (ComponentTransversal.enumerations _
        (reductive hr hm (torsion hm (hR.1 s hs).2)) _ (union_section G s u)).2
      exact ⟨T,fun _ => hT⟩
    · exact ⟨∅,fun h => (hs h).elim⟩
  choose T hT using h
  exact ⟨⟨R,T,hR,hT⟩⟩

namespace Enumeration

variable (D : Enumeration G r u)

def labels := D.first.biUnion fun s => (D.second s).image (label G s)

def sum := ∑ s ∈ D.first, (componentOrder (cent G s) : ℝ)⁻¹ *
  eWeight constants (full G s) (D.second s)

theorem injective (hs : s ∈ D.first) {s' t'} (hs' : s' ∈ D.first)
    (he : label G s t = label G s' t') : s = s' := by
  obtain ⟨a,ha,h,_⟩ := label_eq.mp he
  obtain ⟨hm,hr⟩ := D.outer.1 s' hs'
  exact (D.outer.2 s' hm hr).unique ⟨hs,a,ha,h⟩ ⟨hs',self _ _⟩

theorem total (ha : Algebraic G) (hu : u ∈ G) : D.sum = ∑ p ∈ D.labels, value G p := by
  have hd : (D.first : Set _).PairwiseDisjoint (fun s => (D.second s).image (label G s)) := by
    intro s hs s' hs' hn
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨t',_,he⟩ := Finset.mem_image.mp hp'
    exact hn (D.injective hs hs' he.symm)
  unfold sum labels
  rw [Finset.sum_biUnion hd]
  exact Finset.sum_congr rfl fun s hs => row ha hu (D.inner s hs)

theorem contains (ha : Algebraic G) (hu : u ∈ G) (hs : s ∈ Component G r)
    (ht : t ∈ sectionAt G s u) (he : Elliptic (full G s) t) : label G s t ∈ D.labels := by
  obtain ⟨x,⟨hx,a,ha',hax⟩,_⟩ := D.outer.2 s hs (relevant ha ht.1 he)
  subst x
  have h1 := (carries_full (neutral_le_self G ha') s t).mp ht.1
  have h2 := conj_component hu ht.2 ha'
  have h3 := transport_ell ha ha' ht.1 he
  obtain ⟨y,⟨hy,b,hb,hby⟩,_⟩ := (D.inner _ hx).2 _ ⟨h1,h2⟩ h3
  rw [CommutingPair.connected] at hb
  have hb' := neutral_le_self _ hb
  refine Finset.mem_biUnion.mpr ⟨_,hx,Finset.mem_image.mpr ⟨y,hy,?_⟩⟩
  apply label_eq.mpr
  refine ⟨b*a,(neutral G).mul_mem hb'.1 ha',?_,?_⟩
  · change b*a*s*(b*a)⁻¹ = a*s*a⁻¹
    calc
      _ = b*(a*s*a⁻¹)*b⁻¹ := by group
      _ = _ := mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_singleton_iff.mp hb'.2)
  · change b*a*t*(b*a)⁻¹ = y
    rw [← hby]
    group

theorem switch (E : Enumeration G u r) (ha : Algebraic G) (hr : r ∈ G) {p} (hp : p ∈ D.labels) :
    flip p ∈ E.labels ∧ value G p = value G (flip p) := by
  obtain ⟨s,hs,h⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨⟨hm,hu⟩,he⟩ := (D.inner s hs).1 t ht
  have hs' := (D.outer.1 s hs).1
  have hg := mem_group hr hs'
  have hst : s ∈ full G t := ⟨hg,Subgroup.mem_centralizer_singleton_iff.mpr
    (Subgroup.mem_centralizer_singleton_iff.mp hm.2).symm⟩
  rw [flip_label]
  refine ⟨E.contains ha hr hu ⟨hst,hs'⟩ ((elliptic_swap ha hg hm).mp he),?_⟩
  rw [value_label,value_label,joint_swap]

theorem interchange (E : Enumeration G u r) (ha : Algebraic G) (hr : r ∈ G) (hu : u ∈ G) :
    D.sum = E.sum := by
  rw [D.total ha hu,E.total ha hr]
  exact Finset.sum_bij' (fun p _ => flip p) (fun p _ => flip p)
    (fun _ hp => (D.switch E ha hr hp).1) (fun _ hp => (E.switch D ha hu hp).1)
    (fun p _ => involutive p) (fun p _ => involutive p) (fun _ hp => (D.switch E ha hr hp).2)

end Enumeration
end Langlands.Stabilization.StandardModel.CommutingPair
