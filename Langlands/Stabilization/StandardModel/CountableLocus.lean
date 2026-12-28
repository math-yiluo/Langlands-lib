import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Algebraic.LinearIndependent
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.RingTheory.Polynomial.Basic

/-! # Simultaneous nonvanishing over the complex numbers -/

noncomputable section
open scoped Classical Cardinal
namespace Langlands.Stabilization.StandardModel.CountableLocus

open MvPolynomial Filter Cardinal

variable {σ ι T : Type}

theorem point [Countable σ] (J : Ideal (MvPolynomial σ ℂ)) (hj : J ≠ ⊤) :
    ∃ v : σ → ℂ, ∀ p ∈ J, eval v p = 0 := by
  obtain ⟨I,hi,hji⟩ := Ideal.exists_le_maximal J hj
  let _ : Field (MvPolynomial σ ℂ ⧸ I) := Ideal.Quotient.field I
  let q := Ideal.Quotient.mkₐ ℂ I
  have hr : Module.rank ℂ (MvPolynomial σ ℂ ⧸ I) ≤ ℵ₀ := by
    refine (q.toLinearMap.rank_le_of_surjective (Ideal.Quotient.mk_surjective (I := I))).trans ?_
    have h := (basisMonomials σ ℂ).mk_eq_rank
    simp only [lift_id] at h
    rw [← h]
    exact mk_le_aleph0
  have halg : Algebra.IsAlgebraic ℂ (MvPolynomial σ ℂ ⧸ I) := by
    constructor
    intro x
    by_contra ht
    have h : #ℂ ≤ ℵ₀ := (Transcendental.linearIndependent_sub_inv ht).cardinal_le_rank.trans hr
    rw [mk_complex] at h
    exact (not_lt_of_ge h) aleph0_lt_continuum
  let f : (MvPolynomial σ ℂ ⧸ I) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  let v (i : σ) := f (q (X i))
  have he : aeval v = f.comp q := by ext; simp [v]
  refine ⟨v,fun p hp => ?_⟩
  have hq : q p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hji hp)
  simpa [hq] using DFunLike.congr_fun he p

def eventual (u : T → σ → ℂ) : Ideal (MvPolynomial σ ℂ) where
  carrier := {p | ∀ᶠ t in cofinite, eval (u t) p = 0}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact Eventually.of_forall fun t => map_zero (eval (u t))
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    exact (Eventually.and hp hq).mono fun t ht => by rw [map_add,ht.1,ht.2,add_zero]
  smul_mem' := by
    intro p q hq
    simp only [Set.mem_ofPred_eq] at hq ⊢
    exact Eventually.mono hq fun t ht => by rw [smul_eq_mul,map_mul,ht,mul_zero]

theorem simultaneous [Countable σ] [Countable ι] [Infinite T]
    (u : T → σ → ℂ) (p : ι → MvPolynomial σ ℂ)
    (hp : ∀ i, ∀ᶠ t in cofinite, eval (u t) (p i) ≠ 0) :
    ∃ v : σ → ℂ, (∀ q ∈ eventual u, eval v q = 0) ∧ ∀ i, eval v (p i) ≠ 0 := by
  let w (t : T) : σ ⊕ ι → ℂ := Sum.elim (u t) (fun i => (eval (u t) (p i))⁻¹)
  have h : eventual w ≠ ⊤ := by
    intro he
    have ho : (1 : MvPolynomial (σ ⊕ ι) ℂ) ∈ eventual w := he.symm ▸ Submodule.mem_top
    obtain ⟨t,ht⟩ := (show ∀ᶠ t in cofinite, eval (w t) 1 = 0 from ho).exists
    simp at ht
  obtain ⟨v,hv⟩ := point _ h
  refine ⟨v ∘ Sum.inl, ?_, ?_⟩
  · intro q hq
    rw [← eval_rename]
    apply hv
    change ∀ᶠ t in cofinite, eval (w t) (rename Sum.inl q) = 0
    simp_rw [eval_rename]
    exact hq
  · intro i
    have he : rename Sum.inl (p i) * X (Sum.inr i) - 1 ∈ eventual w := by
      apply (hp i).mono
      intro t ht
      rw [map_sub,map_mul,eval_X,eval_rename,map_one]
      exact sub_eq_zero.mpr (mul_inv_cancel₀ ht)
    have hh := hv _ he
    rw [map_sub,map_mul,eval_rename,map_one,sub_eq_zero] at hh
    exact left_ne_zero_of_mul_eq_one hh

theorem thin [Finite σ] [Infinite T] (u : T → σ → ℂ) :
    ∃ s : Set T, s.Infinite ∧ ∀ p : MvPolynomial σ ℂ,
      (∃ t : s, eval (u t) p ≠ 0) → ∀ᶠ t : s in cofinite, eval (u t) p ≠ 0 := by
  let J (s : Set T) := vanishingIdeal ℂ (u '' s)
  let A := {I : Ideal (MvPolynomial σ ℂ) | ∃ s : Set T, s.Infinite ∧ J s = I}
  have ha : A.Nonempty := ⟨_,Set.univ,Set.infinite_univ,rfl⟩
  obtain ⟨_,⟨s,hs,rfl⟩,hm⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherianRing (MvPolynomial σ ℂ)) A ha
  refine ⟨s,hs,?_⟩
  rintro p ⟨t,ht⟩
  rw [eventually_cofinite]
  simp only [ne_eq, not_not]
  by_contra hinf
  let z := {i : s | eval (u i) p = 0}
  let s' := Subtype.val '' z
  have hz : z.Infinite := hinf
  have hs' : s'.Infinite := hz.image Subtype.val_injective.injOn
  have hsub : s' ⊆ s := by rintro _ ⟨i,_,rfl⟩; exact i.property
  apply hm (J s') ⟨s',hs',rfl⟩
  refine lt_of_le_not_ge (vanishingIdeal_anti_mono (Set.image_mono hsub)) ?_
  intro h
  have hp : p ∈ J s' := by
    apply mem_vanishingIdeal_iff.mpr
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact hi
  exact ht (mem_vanishingIdeal_iff.mp (h hp) _ ⟨t,t.property,rfl⟩)

end Langlands.Stabilization.StandardModel.CountableLocus
