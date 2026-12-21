import Langlands.TraceFormula.Ordinary.LeviDescent
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Passage from noninvariant to invariant spectral integrals at a fixed radius -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped Classical

universe u v w

namespace Langlands.TraceFormula.Ordinary.LeviSystem

variable {F : Type u} [Field F] {S : LeviSystem F}
  {H : S.Levi → Type v} {P : S.Levi → Type w}
  (φ : ∀ L M : S.Levi, M < L → H L → H M)
  (J : ∀ L M : S.Levi, M ≤ L → P M → H L → ℂ)

/-- Extend the weighted character by zero off the overgroups of the inducing Levi. -/
def weightedTerm (L M : S.Levi) (π : P M) (f : H L) : ℂ :=
  if h : M ≤ L then J L M h π f else 0

/-- Local unweighted subtraction. The parameter need not be tempered. -/
def localTerm (L M : S.Levi) (π : P M) (f : H L) : ℂ :=
  subtractProper (fun _ _ => 1) φ (fun N => weightedTerm J N M π) L f

theorem localTerm_eq (L M : S.Levi) (π : P M) (f : H L) :
    localTerm φ J L M π f = weightedTerm J L M π f - ∑ N : S.Levi,
      if h : N < L then localTerm φ J N M π (φ L N h f) else 0 := by
  unfold localTerm
  rw [subtractProper_eq]
  simp only [one_mul]

theorem localTerm_zero (L M : S.Levi) (π : P M) (f : H L) (h : ¬ M ≤ L) :
    localTerm φ J L M π f = 0 := by
  induction L using WellFoundedLT.induction with
  | ind L ih =>
    rw [localTerm_eq, weightedTerm, dite_eq_right h, Finset.sum_eq_zero, sub_zero]
    intro N _
    split
    · next hN => exact ih N hN _ fun hM => h (hM.trans hN.le)
    · rfl

@[simp] theorem localTerm_self (M : S.Levi) (π : P M) (f : H M) :
    localTerm φ J M M π f = J M M le_rfl π f := by
  rw [localTerm_eq, weightedTerm, dite_eq_left le_rfl, Finset.sum_eq_zero, sub_zero]
  intro N _
  split
  · next hN => exact localTerm_zero φ J N M π _ hN.not_ge
  · rfl

/-- The matching of the weighted character with the trace of its lifted image at `π`
forces vanishing on all strict overgroups. -/
theorem localTerm_of_match (M : S.Levi) (π : P M)
    (hπ : ∀ N (h : M < N) (f : H N), J N M h.le π f = J M M le_rfl π (φ N M h f))
    (L : S.Levi) (h : M < L) (f : H L) : localTerm φ J L M π f = 0 := by
  induction L using WellFoundedLT.induction with
  | ind L ih =>
    rw [localTerm_eq, weightedTerm, dite_eq_left h.le, Finset.sum_eq_single M]
    · rw [dite_eq_left h, localTerm_self, hπ L h f, sub_self]
    · intro N _ hne
      split
      · next hN =>
          by_cases hMN : M ≤ N
          · exact ih N hN (lt_of_le_of_ne hMN (Ne.symm hne)) _
          · exact localTerm_zero φ J N M π _ hMN
      · rfl
    · simp

variable [∀ M, MeasurableSpace (P M)] (μ : ∀ M, Measure (P M)) (a : ∀ M, P M → ℂ)

/-- A fixed-radius sum of spectral integrals with the internal Weyl order ratios. -/
def spectralSum (B : ∀ L M : S.Levi, P M → H L → ℂ) (L : S.Levi) (f : H L) : ℂ :=
  ∑ M : S.Levi, S.weight L M * ∫ π, a M π * B L M π f ∂μ M

/-- The self-indexed summand integrates ordinary traces with the full coefficient. -/
def unitaryTerm (L : S.Levi) (f : H L) : ℂ :=
  ∫ π, a L π * J L L le_rfl π f ∂μ L

theorem spectralSum_split (L : S.Levi) (f : H L) :
    spectralSum μ a (localTerm φ J) L f = unitaryTerm J μ a L f +
      ∑ M ∈ Finset.univ.erase L, S.weight L M * ∫ π, a M π * localTerm φ J L M π f ∂μ M := by
  unfold spectralSum unitaryTerm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ L)]
  simp only [weight_self, one_mul, localTerm_self]

variable (hi : ∀ L M (h : M ≤ L) (f : H L), Integrable (fun π => a M π * J L M h π f) (μ M))
include hi

theorem integrable_weightedTerm (L M : S.Levi) (f : H L) :
    Integrable (fun π => a M π * weightedTerm J L M π f) (μ M) := by
  by_cases h : M ≤ L
  · simpa only [weightedTerm, dite_eq_left h] using hi L M h f
  · simp only [weightedTerm, dite_eq_right h, mul_zero]
    exact integrable_zero _ _ _

/-- Absolute integrability of each subtracted character with its coefficient. -/
theorem integrable_localTerm (L M : S.Levi) (f : H L) :
    Integrable (fun π => a M π * localTerm φ J L M π f) (μ M) := by
  induction L using WellFoundedLT.induction with
  | ind L ih =>
    simp only [localTerm_eq φ J L, mul_sub, Finset.mul_sum]
    refine (integrable_weightedTerm J μ a hi L M f).sub (integrable_finsetSum _ ?_)
    intro N _
    by_cases h : N < L
    · simp only [dite_eq_left h]
      exact ih N h (φ L N h f)
    · simp only [dite_eq_right h, mul_zero]
      exact integrable_zero _ _ _

theorem integral_localTerm (L M : S.Levi) (f : H L) :
    (∫ π, a M π * localTerm φ J L M π f ∂μ M) =
    (∫ π, a M π * weightedTerm J L M π f ∂μ M) - ∑ N : S.Levi,
      if h : N < L then (∫ π, a M π * localTerm φ J N M π (φ L N h f) ∂μ M) else 0 := by
  let B (N : S.Levi) (π : P M) : ℂ :=
    a M π * (if h : N < L then localTerm φ J N M π (φ L N h f) else 0)
  have hB : ∀ N ∈ (Finset.univ : Finset S.Levi), Integrable (B N) (μ M) := by
    intro N _
    by_cases h : N < L
    · simpa only [B, dite_eq_left h] using integrable_localTerm φ J μ a hi N M (φ L N h f)
    · simp only [B, dite_eq_right h, mul_zero]
      exact integrable_zero _ _ _
  simp only [localTerm_eq φ J L, mul_sub, Finset.mul_sum]
  rw [integral_sub (integrable_weightedTerm J μ a hi L M f) (integrable_finsetSum _ hB),
    integral_finsetSum _ hB]
  congr 1
  apply Finset.sum_congr rfl
  intro N _
  by_cases h : N < L <;> simp [B, h]

/-- Given the noninvariant expansion throughout the Levi system, global weighted
subtraction is the spectral integral of local unweighted subtraction. -/
theorem spectralDescent (A : ∀ L, H L → ℂ)
    (hA : ∀ L f, A L f = spectralSum μ a (weightedTerm J) L f) (L : S.Levi) (f : H L) :
    subtractProper S.weight φ A L f = spectralSum μ a (localTerm φ J) L f := by
  induction L using WellFoundedLT.induction with
  | ind L ih =>
    rw [subtractProper_eq, hA]
    unfold spectralSum
    simp only [integral_localTerm φ J μ a hi L, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm (f := fun M N => S.weight L M *
      (if h : N < L then (∫ π, a M π * localTerm φ J N M π (φ L N h f) ∂μ M) else 0))]
    refine Finset.sum_congr rfl fun N _ => ?_
    by_cases h : N < L
    · simp only [dite_eq_left h, ih N h, spectralSum, Finset.mul_sum, ← mul_assoc, weight_mul]
    · simp [h]

end Langlands.TraceFormula.Ordinary.LeviSystem
