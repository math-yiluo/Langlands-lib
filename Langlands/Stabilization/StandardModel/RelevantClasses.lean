import Langlands.Stabilization.StandardModel.CommutingPair

/-! Finite sets of possible first coordinates of elliptic commuting pairs. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.CommutingPair

open Endoscopy.Parameter Coefficient SigmaRecursion EllipticLift ComponentSlice
  ConnectedTransversal EllipticIndependence

variable {n : ℕ} {G A B : Subgroup (ComplexGL n)} {a r s : ComplexGL n}

theorem carries_full (ha : a ∈ G) (s) :
    SigmaUnionReduction.Carries (full G s) (full G (a*s*a⁻¹)) a := by
  intro y
  simp only [full,Subgroup.mem_inf,Subgroup.mem_centralizer_singleton_iff]
  have h : y ∈ G ↔ a*y*a⁻¹ ∈ G := by
    refine ⟨fun hy => G.mul_mem (G.mul_mem ha hy) (G.inv_mem ha),fun hy => ?_⟩
    simpa [mul_assoc] using G.mul_mem (G.mul_mem (G.inv_mem ha) hy) ha
  rw [← h]
  simp [mul_assoc]
  intro _
  rw [← mul_assoc,← mul_assoc,mul_left_inj]

theorem center_finite : Finite (Z A) ↔ Finite (Subgroup.center A) := by
  constructor
  · intro h
    let f (x : Subgroup.center A) : Z A := ⟨x.val.val,x.val.property,
      Subgroup.mem_centralizer_iff.mpr fun y hy =>
        congrArg Subtype.val (Subgroup.mem_center_iff.mp x.property ⟨y,hy⟩)⟩
    exact Finite.of_injective f fun _ _ he => Subtype.ext (Subtype.ext
      (congrArg (fun u : Z A => u.val) he))
  · intro h
    let f (x : Z A) : Subgroup.center A := ⟨⟨x.val,x.property.1⟩,
      Subgroup.mem_center_iff.mpr fun y => Subtype.ext
        (Subgroup.mem_centralizer_iff.mp x.property.2 y.val y.property)⟩
    exact Finite.of_injective f fun _ _ he => Subtype.ext
      (congrArg (fun u : Subgroup.center A => u.val.val) he)

theorem relevant_conj (ha : a ∈ G) (h : Relevant G s) : Relevant G (a*s*a⁻¹) := by
  have := center_finite.mp (show Finite (Z (full G s)) from h)
  exact center_finite.mpr (Finite.of_equiv _ (Subgroup.centerCongr
    (transport (carries_full ha s))).toEquiv)

theorem slice_finite {k : ℕ} (hk : 0 < k) (hp : s^k = 1)
    (Q : BasedTorus (neutral (cent G s))) :
    {x | x ∈ TorsionCoset.coset s Q.T ∧ Relevant G x}.Finite := by
  have hQ := Q.le.trans (neutral_le_self _)
  exact ComponentTransversal.finite_of_center hk hp Q.chart hQ (Relevant G) (full G)
    (fun _ ht => ((within Q.chart hQ ht).trans (neutral_le_self _)).trans (le G _))
    (fun _ => inf_le_right) (fun _ h => h)

def classes (G : Subgroup (ComplexGL n)) (r : ComplexGL n) :=
  orbit G '' {s | s ∈ Component G r ∧ Relevant G s}

theorem mem_group (hr : r ∈ G) (hs : s ∈ Component G r) : s ∈ G := by
  simpa using G.mul_mem (neutral_le_self G (show s*r⁻¹ ∈ neutral G from hs)) hr

theorem finite_classes (hr : Reductive G) (hg : r ∈ G) : (classes G r).Finite := by
  by_cases h : ∃ s ∈ Component G r, Relevant G s
  · obtain ⟨s,hs,he⟩ := h
    have hsf := torsion (mem_group hg hs) he
    obtain ⟨k,hk,hp⟩ := hsf.exists_pow_eq_one
    obtain ⟨Q⟩ := MaximalTorus.exists_based (neutral (cent G s))
    refine ((slice_finite hk hp Q).image (orbit G)).subset ?_
    rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
    obtain ⟨P⟩ := MaximalTorus.exists_based (neutral (cent G x))
    have hx'' : x ∈ Component G s := by rwa [SigmaUnionReduction.same.mpr hs]
    obtain ⟨a,ha,_,ht⟩ := overlap hr (mem_group hg hx) (mem_group hg hs) hx''
      (torsion (mem_group hg hx) hx') hsf P Q
    exact ⟨_,⟨ht,relevant_conj (neutral_le_self _ ha) hx'⟩,same ⟨a,ha,rfl⟩⟩
  · refine Set.finite_empty.subset ?_
    rintro _ ⟨s,⟨hs,he⟩,_⟩
    exact (h ⟨s,hs,he⟩).elim

def Reps (G : Subgroup (ComplexGL n)) (r : ComplexGL n) (R : Finset (ComplexGL n)) : Prop :=
  (∀ x ∈ R, x ∈ Component G r ∧ Relevant G x) ∧
    ∀ x ∈ Component G r, Relevant G x → ∃! y, y ∈ R ∧ y ∈ orbit G x

theorem reps (hr : Reductive G) (hg : r ∈ G) : ∃ R, Reps G r R := by
  let J := classes G r
  let _ : Finite J := (finite_classes hr hg).to_subtype
  choose f hf using fun j : J => j.property
  have h := Set.finite_range f
  refine ⟨h.toFinset,?_,?_⟩
  · intro x hx
    obtain ⟨j,rfl⟩ := h.mem_toFinset.mp hx
    exact (hf j).1
  · intro x hx he
    let j : J := ⟨orbit G x,x,⟨hx,he⟩,rfl⟩
    have hj : orbit G (f j) = orbit G x := (hf j).2
    refine ⟨f j,⟨h.mem_toFinset.mpr ⟨j,rfl⟩,hj ▸ self G (f j)⟩,?_⟩
    rintro y ⟨hy,hy'⟩
    obtain ⟨i,rfl⟩ := h.mem_toFinset.mp hy
    exact congrArg f (Subtype.ext ((hf i).2.symm.trans (same hy')))

end Langlands.Stabilization.StandardModel.CommutingPair
