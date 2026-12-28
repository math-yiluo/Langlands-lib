import Langlands.Stabilization.StandardModel.ProjectionDeterminants

/-! # Central tori are detected by determinants on invariant summands -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.ProjectionDeterminants

open Endoscopy.Parameter TangentExp LaurentImage TorusCentralizer

variable {n d : ℕ} {G T : Subgroup (ComplexGL n)}

theorem unique {s : Finset (Lattice d)} (A B : s → Mat n)
    (h : ∀ z : Points d, ∑ a : s, torusCharacter a.val z • A a =
      ∑ a : s, torusCharacter a.val z • B a) : ∀ a, A a = B a := by
  obtain ⟨z,_,hz⟩ := TorsionSeparation.exists_point s
  intro a
  apply sub_eq_zero.mp
  refine coefficients hz (fun i => A i - B i) ?_ a
  intro k
  simp only [smul_sub, Finset.sum_sub_distrib, h, sub_self]

theorem character_values (a : Lattice d) (ha : a ≠ 0) (t : ℂ) (ht : t ≠ 0) :
    ∃ z : Points d, torusCharacter a z = t := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  obtain ⟨v,hv⟩ := TorusLattice.zpow_surjective hi (Units.mk0 t ht)
  refine ⟨Function.update 1 i v,?_⟩
  unfold torusCharacter
  rw [Finset.prod_eq_single i]
  · simp [hv]
  · intro j _ hj
    simp [hj]
  · simp

theorem projections (c : TorusChart T) :
    ∃ s : Finset (Lattice c.rank), ∃ A : Lattice c.rank → Mat n,
      (∀ z, (c.coord z).val.val = ∑ a : s, torusCharacter a.val z • A a.val) ∧
      (∀ w, ∀ a : s, A a.val * (c.coord w).val.val = torusCharacter a.val w • A a.val) ∧
      (∀ a b : s, A a.val * A b.val = if b = a then A a.val else 0) := by
  obtain ⟨s,A,he⟩ := expansion c
  let M (z : Points c.rank) := (c.coord z).val.val
  have weight (w : Points c.rank) : ∀ a : s,
      A a.val * M w = torusCharacter a.val w • A a.val := by
    apply unique
    intro z
    have h : M z * M w = M (z*w) := by simp [M]
    rw [show M z = _ from he z, show M (z*w) = _ from he (z*w)] at h
    simpa only [Finset.sum_mul,smul_mul_assoc,torusCharacter,Pi.mul_apply,mul_zpow,
      Units.val_mul,Finset.prod_mul_distrib,mul_smul] using h
  refine ⟨s,A,he,weight,fun a => ?_⟩
  apply unique
  intro z
  have h := weight z a
  rw [show M z = _ from he z,Finset.mul_sum] at h
  simpa only [mul_smul_comm,smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true] using h

theorem no_torus (c : TorusChart T) (ht : T ≤ kernel G)
    (hc : ∀ t ∈ T, ∀ g ∈ G, t*g = g*t) : T = ⊥ := by
  obtain ⟨s,A,he,weight,orth⟩ := projections c
  let M (z : Points c.rank) := (c.coord z).val.val
  have proj (a : s) : A a.val * A a.val = A a.val := by simpa using orth a a
  have comm (g) (hg : g ∈ G) : ∀ a : s, A a.val * g.val = g.val * A a.val := by
    apply unique
    intro z
    have h := congrArg Units.val (hc _ (c.coord z).property g hg)
    simp only [Units.val_mul,he,Finset.mul_sum,Finset.sum_mul,smul_mul_assoc,mul_smul_comm] at h
    exact h
  have hz (a : s) (ha : a.val ≠ 0) : A a.val = 0 := by
    let p : Projection G := ⟨_,proj a,fun g hg => comm g hg a⟩
    apply vanishing _ (proj a)
    intro t h
    obtain ⟨z,rfl⟩ := character_values a.val ha t h
    have hv := (ht (c.coord z).property).2 p
    change (1 + A a.val * ((c.coord z).val.val - 1)).det = 1 at hv
    rwa [mul_sub,weight,mul_one,← one_smul ℂ (A a.val),smul_smul,mul_one,← sub_smul] at hv
  apply bot_unique
  intro t h
  obtain ⟨z,hz'⟩ := c.coord.surjective ⟨t,h⟩
  have hh : M z = M 1 := by
    unfold M
    rw [he,he]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases e : a.val = 0
    · simp [e,torusCharacter]
    · simp [hz a e]
  rw [Subgroup.mem_bot]
  exact Units.ext (by simpa [M,hz'] using hh)

end Langlands.Stabilization.StandardModel.ProjectionDeterminants
