import Langlands.Stabilization.StandardModel.WeylCoordinates
import Langlands.Stabilization.StandardModel.TorusLattice
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Characters visible in a matrix representation of a torus -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.LaurentImage

open Endoscopy.Parameter Coefficient WeylCoordinates MvPolynomial

abbrev Points (d : ℕ) := Fin d → ℂˣ
abbrev Lattice (d : ℕ) := Fin d → ℤ
abbrev Equations (n : ℕ) := MvPolynomial (Bool × Fin n × Fin n) ℂ

variable {d n : ℕ} (ρ : Points d →* ComplexGL n)

def regular : Submodule ℂ (Points d → ℂ) where
  carrier := {f | ∃ p : Equations n, ∀ z, eval (matrixCoords (ρ z)) p = f z}
  zero_mem' := ⟨0,fun _ => map_zero _⟩
  add_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q,fun z => by rw [map_add,hp,hq]; rfl⟩
  smul_mem' := by
    rintro c f ⟨p,hp⟩
    exact ⟨C c * p,fun z => by rw [map_mul,eval_C,hp]; rfl⟩

theorem translate (x : Points d) {f} (h : f ∈ regular ρ) :
    (fun z => f (x*z)) ∈ regular ρ := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := matrixCoords_translate (ρ x) 1 p
  exact ⟨q,fun z => by rw [hq,mul_one,← map_mul,hp]⟩

theorem inverse {f} (h : f ∈ regular ρ) : (fun z => f z⁻¹) ∈ regular ρ := by
  obtain ⟨p,hp⟩ := h
  let s (u : Bool × Fin n × Fin n) := (!u.1,u.2)
  have he (z : Points d) : matrixCoords (ρ z) ∘ s = matrixCoords (ρ z⁻¹) := by
    funext ⟨b,i,j⟩
    cases b <;> simp [s,matrixCoords]
  exact ⟨rename s p,fun z => by rw [eval_rename,he,hp]⟩

def weights : Submodule ℤ (Lattice d) :=
  AddSubgroup.toIntSubmodule
    { carrier := {a | torusCharacter a ∈ regular ρ}
      zero_mem' := ⟨1,fun z => by simp [torusCharacter]⟩
      add_mem' := by
        rintro a b ⟨p,hp⟩ ⟨q,hq⟩
        exact ⟨p*q,fun z => by rw [map_mul,hp,hq,character_add]⟩
      neg_mem' := by
        intro a h
        have he : torusCharacter (-a) = fun z => torusCharacter a z⁻¹ := by
          funext z
          simp [torusCharacter,inv_zpow']
        change torusCharacter (-a) ∈ regular ρ
        rw [he]
        exact inverse ρ h }

private theorem extract (s : Finset (Lattice d)) (c : Lattice d → ℂ)
    (h : (∑ b ∈ s, c b • torusCharacter b) ∈ regular ρ)
    {a} (ha : a ∈ s) (hc : c a ≠ 0) : a ∈ weights ρ := by
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases hs : ∀ b ∈ s, b = a
    · have he : s = {a} := Finset.eq_singleton_iff_unique_mem.mpr ⟨ha,hs⟩
      rw [he,Finset.sum_singleton] at h
      have hi := (regular ρ).smul_mem (c a)⁻¹ h
      rw [inv_smul_smul₀ hc] at hi
      exact hi
    push Not at hs
    obtain ⟨b,hb,hne⟩ := hs
    obtain ⟨x,hx⟩ : ∃ x, torusCharacter a x ≠ torusCharacter b x := by
      by_contra! h'
      exact hne (character_inj h').symm
    let k := fun j => c j * (torusCharacter j x - torusCharacter b x)
    refine ih (s.erase b) (Finset.erase_ssubset hb) k ?_
      (Finset.mem_erase.mpr ⟨hne.symm,ha⟩) (mul_ne_zero hc (sub_ne_zero.mpr hx))
    have ht := (regular ρ).sub_mem (translate ρ x h) ((regular ρ).smul_mem (torusCharacter b x) h)
    have he : ∑ j ∈ s.erase b, k j • torusCharacter j =
        (fun z => (∑ j ∈ s, c j • torusCharacter j) (x*z)) -
          torusCharacter b x • ∑ j ∈ s, c j • torusCharacter j := by
      have hs := Finset.sum_erase_add s (fun j => k j • torusCharacter j) hb
      rw [show k b = 0 by simp [k],zero_smul,add_zero] at hs
      rw [hs]
      ext z
      simp only [Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hj : torusCharacter j (x*z) = torusCharacter j x * torusCharacter j z := by
        simp [torusCharacter,mul_zpow,Finset.prod_mul_distrib]
      rw [hj]
      unfold k
      ring
    rw [he]
    exact ht

theorem span {f : Points d → ℂ} (h : f ∈ regular ρ) (hf : f ∈ functions d) :
    f ∈ Submodule.span ℂ (Set.range fun a : weights ρ => torusCharacter a.val) := by
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  apply Submodule.sum_mem
  intro a ha
  have hm := extract ρ c.support c h ha (Finsupp.mem_support_iff.mp ha)
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a,hm⟩,rfl⟩)

end Langlands.Stabilization.StandardModel.LaurentImage
