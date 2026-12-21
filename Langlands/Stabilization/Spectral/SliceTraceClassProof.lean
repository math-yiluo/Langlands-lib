import Langlands.Stabilization.Spectral.SliceTraceClass
import Langlands.Analysis.LeftModulusFactorizationProof
import Mathlib.Tactic.Linarith

/-! # Trace class of a weak integral and of the compressed zero-height slice

A weakly integrable family of trace-class operators whose trace norms in one Hilbert basis
have an integrable majorant has a trace-class weak integral (`traceClass_weak_integral`).
Applied to the compressed height-twisted operators, with Fourier inversion at height zero,
this proves `SliceTraceClassStatement` (`sliceTraceClass`). -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open scoped InnerProductSpace

namespace Langlands.Stabilization.Spectral

universe u v w

section Weak

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Reverse the factorization of a bounded operator by its left modulus. -/
private theorem modulus_factor (A : E →L[ℂ] E) :
    ∃ R : E →L[ℂ] E, ‖R‖ ≤ 1 ∧ leftModulus A = A ∘L R := by
  let M := leftModulus A
  have hm : M.adjoint = M :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (CFC.sqrt_nonneg (A * star A))).isSelfAdjoint
  obtain ⟨V, hv, he⟩ := leftModulusFactorization E A
  have ha : A.adjoint = V.adjoint ∘L M := by
    change A = M ∘L V at he
    simpa only [ContinuousLinearMap.adjoint_comp, hm] using
      congrArg ContinuousLinearMap.adjoint he
  have h : M = V ∘L A.adjoint := by
    ext x
    have hs : ‖M x‖ ^ 2 = ‖A.adjoint x‖ ^ 2 := by
      rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right, hm,
        ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right,
        ContinuousLinearMap.adjoint_adjoint]
      change (inner ℂ x ((M * M) x)).re = (inner ℂ x ((A * star A) x)).re
      rw [show M * M = A * star A from CFC.sqrt_mul_sqrt_self _ (mul_star_self_nonneg A)]
    have heq : ⟪M x, V (A.adjoint x)⟫_ℂ = ⟪A.adjoint x, A.adjoint x⟫_ℂ := by
      rw [← V.adjoint_inner_left, ← ContinuousLinearMap.comp_apply, ← ha]
    have hb := (V.le_opNorm (A.adjoint x)).trans (mul_le_of_le_one_left (norm_nonneg _) hv)
    have hz : ‖M x - V (A.adjoint x)‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), heq, inner_self_eq_norm_sq]
      linarith [pow_le_pow_left₀ (norm_nonneg _) hb 2]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _))))
  refine ⟨V.adjoint, by simpa only [LinearIsometryEquiv.norm_map] using hv, ?_⟩
  simpa only [hm, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    using congrArg ContinuousLinearMap.adjoint h

variable {X : Type*} [MeasureSpace X] {s : Set E}

/-- The same integrable majorant controls the absolute diagonal after any right
contraction. Finite sums suffice, even with an uncountable basis. -/
private theorem diagonal_after_contraction (hn : TraceNormBoundsStatement.{u,u,u,u,0})
    (b : HilbertBasis s ℂ E) {T : X → E →L[ℂ] E} (ht : ∀ p, IsTraceClass (T p))
    (hi : ∀ x y, Integrable (fun p => inner ℂ x (T p y)))
    (hg : ∃ g : X → ℝ, Integrable g ∧ ∀ᵐ p, traceNormIn b (T p) ≤ g p)
    (R : E →L[ℂ] E) (hr : ‖R‖ ≤ 1) :
    Summable (fun j => ∫ p, ‖inner ℂ (b j) (T p (R (b j)))‖) := by
  obtain ⟨g, hg, hle⟩ := hg
  refine summable_of_sum_le (c := ∫ p, g p) (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun a => ?_)
  rw [← integral_finsetSum a (fun j _ => (hi (b j) (R (b j))).norm)]
  refine integral_mono_ae (integrable_finsetSum _ (fun j _ => (hi (b j) (R (b j))).norm)) hg ?_
  filter_upwards [hle] with p hp
  let I := ContinuousLinearMap.id ℂ E
  have hid : ‖I‖ ≤ 1 := by apply ContinuousLinearMap.norm_id_le
  have hbase := (hn E s b (T p)).1 (ht p)
  have hpos : 0 ≤ traceNormIn b (T p) :=
    (tsum_nonneg fun _ => norm_nonneg _).trans hbase.2.1
  obtain ⟨htr, hb⟩ := hbase.2.2 E s b I R
  have hsum := (operatorTraceBasis E _ s b htr).1.sum_le_tsum a (fun _ _ => norm_nonneg _)
  refine hsum.trans (((hn E s b _).1 htr).2.1.trans (hb.trans ?_))
  exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) hpos) hr).trans
    ((mul_le_of_le_one_left hpos hid).trans hp)

/-- **Trace class of a weak integral.** If every `T p` is trace class, the matrix
coefficients of `T` are integrable, the trace norms of `T p` in the basis `b` have an
integrable majorant, and `A` is the weak integral of `T`, then `A` is trace class. -/
theorem traceClass_weak_integral (hn : TraceNormBoundsStatement.{u,u,u,u,0})
    (b : HilbertBasis s ℂ E) {T : X → E →L[ℂ] E} (ht : ∀ p, IsTraceClass (T p))
    (hi : ∀ x y, Integrable (fun p => inner ℂ x (T p y)))
    (hg : ∃ g : X → ℝ, Integrable g ∧ ∀ᵐ p, traceNormIn b (T p) ≤ g p)
    (A : E →L[ℂ] E) (ha : ∀ x y, (∫ p, inner ℂ x (T p y)) = inner ℂ x (A y)) :
    IsTraceClass A := by
  obtain ⟨R, hr, he⟩ := modulus_factor A
  refine ⟨s, b, Summable.of_norm_bounded (diagonal_after_contraction hn b ht hi hg R hr) ?_⟩
  intro j
  rw [he, ContinuousLinearMap.comp_apply, ← ha, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)

end Weak

/-- An integrable majorant for the trace norms of the compressed height-twisted operators
gives the full `FourierInput`, including trace class of the compressed zero-height slice. -/
theorem sliceTraceClass : SliceTraceClassStatement.{u, v, w} := by
  intro hn G _ _ μ _ V _ _ _ _ _ H _ _ _ ρ hρ hm F hF hFh h0 W _ U s b T ht hg
  let A := summandCompression W (integratedOperator μ hρ hm (fun g => F (g, 0))
    (integrable_slice μ hF hFh h0) ∘L U)
  have hc (x y : W) (B : H →L[ℂ] H) :
      inner ℂ x (summandCompression W B y) = inner ℂ (x : H) (B y) := by
    simp [summandCompression]
  have hw (z : H) : Integrable (fun p => heightTwistedOperator μ hρ hm hF p z) := by
    simpa only [one_smul] using integrable_weight_smul_heightTwistedOperator μ hρ hm hF hFh
      (fun _ => 1) continuous_const (fun _ => norm_one) z
  have hi (x y : W) : Integrable (fun p => inner ℂ x (T p y)) := by
    simp only [T, hc, ContinuousLinearMap.comp_apply]
    exact (hw (U y)).const_inner (x : H)
  have ha (x y : W) : (∫ p, inner ℂ x (T p y)) = inner ℂ x (A y) := by
    simp only [T, A, hc, ContinuousLinearMap.comp_apply]
    rw [integral_inner (hw (U y)),
      ← integral_fourierChar_smul_heightTwistedOperator μ hρ hm hF hFh h0]
    simp only [inner_zero_right, AddChar.map_zero_eq_one, Circle.coe_one, one_smul]
  refine ⟨ht, traceClass_weak_integral hn b ht hi hg A ha, ?_⟩
  simpa only [ContinuousLinearMap.id_apply, inner_summandCompression,
    ContinuousLinearMap.comp_apply, T] using
    diagonal_after_contraction hn b ht hi hg (ContinuousLinearMap.id ℂ W)
      (by apply ContinuousLinearMap.norm_id_le)

end Langlands.Stabilization.Spectral
