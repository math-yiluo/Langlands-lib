import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Polynomial factors of generalized eigenvectors for the shift -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.ShiftPolynomials

open Polynomial

abbrev Seq := ℕ → ℂ
abbrev Pol := Polynomial ℂ

def shift : Module.End ℂ Seq where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def weighted (a : ℂ) (p : Pol) (n : ℕ) := a ^ n * p.eval (n : ℂ)

private def chooseSeq (k n : ℕ) := (n.choose k : ℂ)

private def newton : Submodule ℂ Seq := Submodule.span ℂ (Set.range chooseSeq)

private theorem const_mem (x : ℂ) : (fun _ => x) ∈ newton := by
  have he : (fun _ : ℕ => x) = x • chooseSeq 0 := by ext; simp [chooseSeq]
  rw [he]
  exact newton.smul_mem _ (Submodule.subset_span ⟨_,rfl⟩)

private theorem primitive {f : Seq} (hf : f ∈ newton) :
    ∃ g ∈ newton, ∀ n, g (n+1) = g n + f n := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,rfl⟩ := hf
    refine ⟨chooseSeq (k+1),Submodule.subset_span ⟨_,rfl⟩,fun n => ?_⟩
    simp [chooseSeq,Nat.choose_succ_succ',add_comm]
  | zero => exact ⟨0,newton.zero_mem,fun _ => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨F,hF,hf⟩ := hf
    obtain ⟨G,hG,hg⟩ := hg
    exact ⟨F+G,newton.add_mem hF hG,fun n => by simp only [Pi.add_apply,hf,hg]; ring⟩
  | smul c f _ hf =>
    obtain ⟨F,hF,hf⟩ := hf
    exact ⟨c • F,newton.smul_mem _ hF,fun n => by simp [hf,mul_add]⟩

private theorem polynomial {f : Seq} (hf : f ∈ newton) :
    ∃ p : Pol, ∀ n : ℕ, f n = p.eval (n : ℂ) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,rfl⟩ := hf
    exact ⟨descPochhammer ℂ k * C (k.factorial : ℂ)⁻¹,fun n => by
      simp [chooseSeq,Nat.cast_choose_eq_descPochhammer_div,div_eq_mul_inv]⟩
  | zero => exact ⟨0,fun _ => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨p,hp⟩ := hf
    obtain ⟨q,hq⟩ := hg
    exact ⟨p+q,fun n => by simp [hp,hq]⟩
  | smul c f _ hf =>
    obtain ⟨p,hp⟩ := hf
    exact ⟨C c * p,fun n => by simp [hp]⟩

variable {a : ℂ} {f : Seq}

private theorem expand (ha : a ≠ 0) (k : ℕ) (hk : ((shift - a • 1) ^ k) f = 0) :
    ∃ g ∈ newton, ∀ n, f n = a ^ n * g n := by
  induction k generalizing f with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at hk
    exact ⟨0,newton.zero_mem,by simp [hk]⟩
  | succ k ih =>
    rw [pow_succ,Module.End.mul_apply] at hk
    obtain ⟨g,hg,he⟩ := ih hk
    obtain ⟨p,hp,hs⟩ := primitive (newton.smul_mem a⁻¹ hg)
    refine ⟨p + fun _ => f 0 - p 0,newton.add_mem hp (const_mem _),?_⟩
    intro n
    simp only [Pi.add_apply]
    induction n with
    | zero => simp
    | succ n hn =>
      have hf : f (n+1) - a * f n = a ^ n * g n := he n
      rw [sub_eq_iff_eq_add.mp hf,hn,hs,Pi.smul_apply,smul_eq_mul,pow_succ]
      field_simp
      ring

theorem of_gen (ha : a ≠ 0) (hf : f ∈ shift.maxGenEigenspace a) :
    ∃ p : Pol, f = weighted a p := by
  obtain ⟨k,hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hf
  obtain ⟨g,hg,he⟩ := expand ha k hk
  obtain ⟨p,hp⟩ := polynomial hg
  exact ⟨p,funext fun n => by rw [he,hp]; rfl⟩

private theorem times_index (k : ℕ) (hk : ((shift - a • 1) ^ k) f = 0) :
    (fun n : ℕ => f n * (n : ℂ)) ∈ shift.maxGenEigenspace a := by
  induction k generalizing f with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at hk
    rw [show (fun n : ℕ => f n * (n : ℂ)) = 0 by ext; simp [hk]]
    exact Submodule.zero_mem _
  | succ k ih =>
    have hf := (Module.End.mem_maxGenEigenspace shift a f).mpr ⟨k+1,hk⟩
    rw [pow_succ,Module.End.mul_apply] at hk
    let g := (shift - a • 1) f
    have hg := (Module.End.mem_maxGenEigenspace shift a g).mpr ⟨k,hk⟩
    have hm := (shift.maxGenEigenspace a).add_mem
      ((shift.maxGenEigenspace a).add_mem (ih hk) hg)
      ((shift.maxGenEigenspace a).smul_mem a hf)
    have he : (shift - a • 1) (fun n : ℕ => f n * (n : ℂ)) =
        (fun n : ℕ => g n * (n : ℂ)) + g + a • f := by
      funext n
      change f (n+1) * ((n+1 : ℕ) : ℂ) - a * (f n * n) =
        (f (n+1) - a * f n) * n + (f (n+1) - a * f n) + a * f n
      push_cast
      ring
    obtain ⟨j,hj⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hm
    exact (Module.End.mem_maxGenEigenspace _ _ _).mpr
      ⟨j+1,by rw [pow_succ,Module.End.mul_apply,he]; exact hj⟩

theorem gen (a : ℂ) (p : Pol) : weighted a p ∈ shift.maxGenEigenspace a := by
  induction p using Polynomial.induction_on with
  | C c =>
    apply (Module.End.mem_maxGenEigenspace _ _ _).mpr
    refine ⟨1,?_⟩
    rw [pow_one]
    funext n
    change weighted a (C c) (n+1) - a * weighted a (C c) n = 0
    simp [weighted,pow_succ]
    ring
  | add p q hp hq =>
    have he : weighted a (p+q) = weighted a p + weighted a q := by ext; simp [weighted,mul_add]
    rw [he]
    exact Submodule.add_mem _ hp hq
  | monomial k c ih =>
    obtain ⟨j,hj⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp ih
    have hm := times_index j hj
    unfold weighted
    simp only [weighted,eval_mul,eval_pow,eval_X,pow_succ,mul_assoc] at hm ⊢
    exact hm

end Langlands.Stabilization.StandardModel.ShiftPolynomials
