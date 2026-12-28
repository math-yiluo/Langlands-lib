import Langlands.Stabilization.StandardModel.SigmaStatement

/-! # Independence of the root sign from the choice of positive roots -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.RootOrientations

open Endoscopy.Parameter Coefficient

variable {n : ℕ} {G : Subgroup (ComplexGL n)}

abbrev Lattice (P : BasedTorus G) := Fin P.chart.rank → ℤ
abbrev root (P : BasedTorus G) (a : Lattice P) := IsRoot (neutral G) P.chart a

structure RootMap (P Q : BasedTorus G) where
  e : Lattice P ≃ₗ[ℤ] Lattice Q
  roots : ∀ a, root P a ↔ root Q (e a)

variable {P Q R : BasedTorus G}

def RootMap.symm (f : RootMap P Q) : RootMap Q P where
  e := f.e.symm
  roots a := by simpa using (f.roots (f.e.symm a)).symm

def RootMap.trans (f : RootMap P Q) (g : RootMap Q R) : RootMap P R where
  e := f.e.trans g.e
  roots a := (f.roots a).trans (g.roots (f.e a))

def pairs (P : BasedTorus G) : Finset (Lattice P) :=
  P.positive.filter fun a => root P (-a)

private theorem positive {a : Lattice P} (ha : a ∈ P.positive) : root P a ∧ -a ∉ P.positive := by
  obtain ⟨v,_,hp⟩ := P.chamber
  refine ⟨((hp a).mp ha).1, fun hn => ?_⟩
  have h := ((hp (-a)).mp hn).2
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, neg_pos] at h
  exact (not_lt_of_ge ((hp a).mp ha).2.le) h

private theorem partition {a : Lattice P} (h : root P a) (h' : root P (-a)) :
    a ∈ P.positive ∨ -a ∈ P.positive := by
  obtain ⟨v,hv,hp⟩ := P.chamber
  rcases lt_or_gt_of_ne (hv a h) with hneg | hpos
  · right
    exact (hp _).mpr ⟨h',by
      simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, neg_pos]
      exact hneg⟩
  exact Or.inl ((hp a).mpr ⟨h,hpos⟩)

private def select (P : BasedTorus G) (a : Lattice P) : Lattice P :=
  if -a ∈ P.positive then -a else a

private def factor (P : BasedTorus G) (a : Lattice P) : ℚ :=
  if -a ∈ P.positive then -1 else 1

private theorem both (f : RootMap P Q) {a : Lattice P} (ha : a ∈ pairs P) :
    root Q (f.e a) ∧ root Q (-f.e a) := by
  obtain ⟨hp,hn⟩ := Finset.mem_filter.mp ha
  exact ⟨(f.roots a).mp (positive hp).1, by rw [← map_neg]; exact (f.roots _).mp hn⟩

private theorem select_mem (f : RootMap P Q) {a : Lattice P} (ha : a ∈ pairs P) :
    select Q (f.e a) ∈ pairs Q := by
  obtain ⟨hp,hn⟩ := both f ha
  apply Finset.mem_filter.mpr
  unfold select
  split
  · exact ⟨by assumption,by rwa [neg_neg]⟩
  · exact ⟨(partition hp hn).resolve_right (by assumption),hn⟩

private theorem select_inv (f : RootMap P Q) {a : Lattice P} (ha : a ∈ pairs P) :
    select P (f.e.symm (select Q (f.e a))) = a := by
  have hp := (Finset.mem_filter.mp ha).1
  have hn := (positive hp).2
  unfold select
  by_cases h : -(f.e a) ∈ Q.positive <;> simp [h,hn,hp]

private theorem change_factor (f : RootMap P Q) (g : RootMap Q R)
    {a : Lattice P} (ha : a ∈ pairs P) :
    factor R (g.e (f.e a)) = factor Q (f.e a) * factor R (g.e (select Q (f.e a))) := by
  by_cases h : -(f.e a) ∈ Q.positive
  · obtain ⟨hp,hn⟩ := both (f.trans g) ha
    rcases partition hp hn with h1 | h2
    · change g.e (f.e a) ∈ R.positive at h1
      simp [select, factor, h, h1, (positive h1).2]
    · change -g.e (f.e a) ∈ R.positive at h2
      have h1 : g.e (f.e a) ∉ R.positive := by simpa using (positive h2).2
      simp [select,factor,h,h2,h1]
  · simp [select,factor,h]

def RootMap.sign (f : RootMap P Q) : ℚ := ∏ a ∈ pairs P, factor Q (f.e a)

theorem RootMap.permute (f : RootMap P P) {M : Type*} [CommMonoid M] (g : Lattice P → M) :
    ∏ a ∈ pairs P, g (if -f.e a ∈ P.positive then -f.e a else f.e a) =
      ∏ a ∈ pairs P, g a := by
  exact Finset.prod_bij' (fun a _ => select P (f.e a)) (fun b _ => select P (f.e.symm b))
    (fun _ h => select_mem f h) (fun _ h => select_mem f.symm h)
    (fun _ h => select_inv f h) (fun _ h => select_inv f.symm h) (fun _ _ => rfl)

theorem RootMap.sign_trans (f : RootMap P Q) (g : RootMap Q R) :
    (f.trans g).sign = f.sign * g.sign := by
  have he : ∏ a ∈ pairs P, factor R (g.e (select Q (f.e a))) = g.sign := by
    refine Finset.prod_bij' (fun a _ => select Q (f.e a)) (fun b _ => select P (f.e.symm b))
      (fun _ h => select_mem f h) (fun _ h => select_mem f.symm h)
      (fun _ h => select_inv f h) (fun _ h => select_inv f.symm h) (fun _ _ => rfl)
  rw [← he, RootMap.sign, RootMap.sign, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a ha => change_factor f g ha

theorem RootMap.sign_ne (f : RootMap P Q) : f.sign ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => by unfold factor; split <;> norm_num

theorem RootMap.conjugate (f : RootMap P Q) (w : RootMap P P) (v : RootMap Q Q)
    (h : ∀ a, v.e (f.e a) = f.e (w.e a)) : w.sign = v.sign := by
  apply mul_left_cancel₀ f.sign_ne
  rw [mul_comm f.sign w.sign,← RootMap.sign_trans,← RootMap.sign_trans]
  exact Finset.prod_congr rfl fun a _ => congrArg (factor Q) (h a).symm

theorem RootMap.sign_eq (f : RootMap P P)
    (A : Matrix (Fin P.chart.rank) (Fin P.chart.rank) ℤ)
    (h : ∀ a, f.e a = A.mulVec a) : f.sign = rootSign P.positive A := by
  have he : f.sign = ∏ a ∈ P.positive, factor P (f.e a) := by
    apply Finset.prod_filter_of_ne
    intro a _ ha
    have hn : -(f.e a) ∈ P.positive := by
      by_contra hn
      exact ha (ite_eq_right hn)
    apply (f.roots (-a)).mpr
    rw [map_neg]
    exact (positive hn).1
  rw [he]
  simp only [factor,h,← Finset.prod_filter, Finset.prod_const, rootSign]

end Langlands.Stabilization.StandardModel.RootOrientations
