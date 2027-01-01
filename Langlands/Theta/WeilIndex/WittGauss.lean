import Langlands.LinearAlgebra.Witt.Quadratic
import Langlands.Theta.Heisenberg.SelfDual
import Mathlib.Analysis.Complex.Circle
import Mathlib.RingTheory.Finiteness.Cardinality

/-! # The phase of a finite quadratic sum on the Witt group -/

noncomputable section

namespace Langlands.Theta.WittGauss

open Langlands.Witt Langlands.HeisenbergGroup
open scoped ComplexConjugate

universe u

variable {k : Type u} [Field k] [Finite k] {ψ : AddChar k ℂ}
  {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Unnormalized sum, also for singular forms. -/
def total (ψ : AddChar k ℂ) (q : QuadraticForm k V) : ℂ :=
  haveI : Finite V := Module.finite_of_finite k
  let _ := Fintype.ofFinite V
  ∑ x, ψ (q x)

theorem total_eq (ψ : AddChar k ℂ) (q : QuadraticForm k V) [fv : Fintype V] :
    total ψ q = ∑ x, ψ (q x) := by
  rw [Subsingleton.elim fv (@Fintype.ofFinite V (Module.finite_of_finite k))]
  rfl

omit [Finite k] in
private theorem cross_zero (hψ : ψ ≠ 1) (P : Space k) [Fintype P.V] {x : P.V} (hx : x ≠ 0) :
    (∑ y, ψ (P.q.polarBilin x y)) = 0 := by
  let χ := ψ.compAddMonoidHom (P.q.polarBilin x).toAddMonoidHom
  change ∑ y, χ y = 0
  apply AddChar.sum_eq_zero_iff_ne_zero.mpr
  intro hχ
  have he : ∀ y ∈ (⊤ : Submodule k P.V), P.q.polarBilin x y = 0 :=
    (mem_charOrthogonal_submodule P.q.polarBilin hψ ⊤).mp (fun y _ => DFunLike.congr_fun hχ y)
  exact hx (LinearMap.ker_eq_bot'.mp P.nonsingular x (by ext y; exact he y trivial))

theorem total_mul_conj (hψ : ψ ≠ 1) (P : Space k) :
    total ψ P.q * conj (total ψ P.q) = Nat.card P.V := by
  have : Finite P.V := Module.finite_of_finite k
  let _ := Fintype.ofFinite P.V
  have hr (y : P.V) : total ψ P.q * conj (ψ (P.q y)) =
      ∑ x, ψ (P.q x) * ψ (P.q.polarBilin x y) := by
    rw [total_eq, Finset.sum_mul]
    symm
    refine Fintype.sum_equiv (Equiv.addRight y) _ _ fun x => ?_
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
      QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, Equiv.coe_addRight]
    congr 1
    abel
  conv_lhs => rhs; rw [total_eq, map_sum]
  simp only [Finset.mul_sum, hr]
  rw [Finset.sum_comm, Fintype.sum_eq_single (0 : P.V)]
  · simp [Nat.card_eq_fintype_card]
  intro x hx
  rw [← Finset.mul_sum, cross_zero hψ P hx, mul_zero]

theorem total_norm (hψ : ψ ≠ 1) (P : Space k) :
    ‖total ψ P.q‖ = Real.sqrt (Nat.card P.V) := by
  have h := total_mul_conj hψ P
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  have h' : ‖total ψ P.q‖ ^ 2 = (Nat.card P.V : ℝ) := by exact_mod_cast h
  rw [← h', Real.sqrt_sq (norm_nonneg _)]

/-- The absolute phase on a nonsingular Witt generator. -/
def onSpace (hψ : ψ ≠ 1) (P : Space k) : Circle :=
  ⟨total ψ P.q / Real.sqrt (Nat.card P.V), by
    have : Finite P.V := Module.finite_of_finite k
    have := Nat.card_pos (α := P.V)
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      total_norm hψ P, div_self (by positivity)]⟩

theorem onSpace_coe (hψ : ψ ≠ 1) (P : Space k) :
    (onSpace hψ P : ℂ) = total ψ P.q / ‖total ψ P.q‖ := by
  rw [total_norm hψ P]
  rfl

theorem onSpace_iso (hψ : ψ ≠ 1) (P Q : Space k) (h : P.q.Equivalent Q.q) :
    onSpace hψ P = onSpace hψ Q := by
  obtain ⟨e⟩ := h
  have : Finite P.V := Module.finite_of_finite k
  have : Finite Q.V := Module.finite_of_finite k
  let _ := Fintype.ofFinite P.V
  let _ := Fintype.ofFinite Q.V
  have ht : total ψ P.q = total ψ Q.q := by
    rw [total_eq, total_eq]
    exact Fintype.sum_equiv e.toLinearEquiv.toEquiv _ _ fun x => congrArg ψ (e.map_app x).symm
  apply Subtype.ext
  rw [onSpace_coe, onSpace_coe, ht]

theorem onSpace_sum (hψ : ψ ≠ 1) (P Q : Space k) :
    onSpace hψ (P.sum Q) = onSpace hψ P * onSpace hψ Q := by
  have : Finite P.V := Module.finite_of_finite k
  have : Finite Q.V := Module.finite_of_finite k
  let _ := Fintype.ofFinite P.V
  let _ := Fintype.ofFinite Q.V
  have ht : total ψ (P.sum Q).q = total ψ P.q * total ψ Q.q := by
    change total ψ (P.q.prod Q.q) = _
    simp only [total_eq, Fintype.sum_prod_type, QuadraticMap.prod_apply,
      AddChar.map_add_eq_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  apply Subtype.ext
  rw [Circle.coe_mul, onSpace_coe, onSpace_coe, onSpace_coe, ht, norm_mul, Complex.ofReal_mul,
    div_mul_div_comm]

theorem onSpace_hyp (hψ : ψ ≠ 1) : onSpace hψ (hyp k) = 1 := by
  let _ := Fintype.ofFinite k
  have ht : total ψ (hyp k).q = (Nat.card k : ℂ) := by
    change total ψ (QuadraticMap.linMulLin (LinearMap.fst k k k) (LinearMap.snd k k k)) = _
    rw [total_eq, Fintype.sum_prod_type, Fintype.sum_eq_single (0 : k)]
    · simp [Nat.card_eq_fintype_card]
    intro x hx
    change ∑ y, ψ.mulShift x y = 0
    exact AddChar.sum_eq_zero_iff_ne_zero.mpr fun h => hψ
      ((ψ.mulShift_unit_eq_one_iff (isUnit_iff_ne_zero.mpr hx)).mp h)
  have h : (Nat.card k : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  apply Subtype.ext
  rw [onSpace_coe, ht, Complex.norm_natCast, Complex.ofReal_natCast, div_self h]
  rfl

/-- Finite Weil character in multiplicative notation. -/
def gamma (hψ : ψ ≠ 1) : Multiplicative (QW k) →* Circle :=
  (QW.lift (fun P => Additive.ofMul (onSpace hψ P))
    (fun P Q h => congrArg Additive.ofMul (onSpace_iso hψ P Q h))
    (fun P Q => congrArg Additive.ofMul (onSpace_sum hψ P Q))
    (congrArg Additive.ofMul (onSpace_hyp hψ))).toMultiplicativeLeft

theorem gamma_ofSpace (hψ : ψ ≠ 1) (P : Space k) :
    gamma hψ (.ofAdd (QW.ofSpace P)) = onSpace hψ P := by
  simp [gamma]

theorem gamma_ofSpace_coe (hψ : ψ ≠ 1) (P : Space k) :
    (gamma hψ (.ofAdd (QW.ofSpace P)) : ℂ) = total ψ P.q / Real.sqrt (Nat.card P.V) := by
  rw [gamma_ofSpace]
  rfl

variable [Invertible (2 : k)]

theorem total_reduce (ψ : AddChar k ℂ) (q : QuadraticForm k V) :
    total ψ q = (Nat.card q.radical : ℂ) * total ψ (reduce q).q := by
  have : Finite V := Module.finite_of_finite k
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite q.radical
  let _ := Fintype.ofFinite (V ⧸ q.radical)
  let e : V ≃ (V ⧸ q.radical) × q.radical :=
    AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := q.radical.toAddSubgroup)
  change total ψ q = (Nat.card q.radical : ℂ) * total ψ (q.lift q.radical le_rfl)
  rw [total_eq, total_eq, Fintype.sum_equiv e (fun x => ψ (q x)) (fun p => ψ (q.lift q.radical le_rfl p.1))
    (fun _ => rfl), Fintype.sum_prod_type, Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

omit [Finite k] [Invertible (2 : k)] in
/-- Positive scalar factors do not change the phase, including the zero-sum convention. -/
theorem phase_of_pos {a : ℝ} (ha : 0 < a) (z : ℂ) :
    a * z / ‖(a : ℂ) * z‖ = z / (‖z‖ : ℂ) := by
  have hn : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, Complex.ofReal_mul,
    mul_div_mul_left _ _ hn]

theorem gamma_classOf (hψ : ψ ≠ 1) (q : QuadraticForm k V) :
    (gamma hψ (.ofAdd (classOf q)) : ℂ) = total ψ q / ‖total ψ q‖ := by
  have : Finite V := Module.finite_of_finite k
  have hp : 0 < (Nat.card q.radical : ℝ) := by exact_mod_cast Nat.card_pos
  rw [classOf, gamma_ofSpace, onSpace_coe, total_reduce ψ q, ← Complex.ofReal_natCast,
    phase_of_pos hp]

omit [Finite k] in
theorem half_ne_one (hψ : ψ ≠ 1) : ψ.mulShift ⅟2 ≠ 1 := by
  have h : IsUnit (⅟(2 : k)) := by
    rw [invOf_eq_inv]
    exact (isUnit_of_invertible (2 : k)).inv
  exact fun he => hψ ((ψ.mulShift_unit_eq_one_iff h).mp he)

/-- The renormalization acts by the half argument of the additive character. -/
def gammaTilde (hψ : ψ ≠ 1) : Multiplicative (QW k) →* Circle := gamma (half_ne_one hψ)

theorem gammaTilde_classOf (hψ : ψ ≠ 1) (q : QuadraticForm k V) :
    gammaTilde hψ (.ofAdd (classOf q)) = gamma hψ (.ofAdd (classOf (⅟(2 : k) • q))) := by
  have : Finite V := Module.finite_of_finite k
  let _ := Fintype.ofFinite V
  have he : total (ψ.mulShift ⅟2) q = total ψ (⅟(2 : k) • q) := by
    rw [total_eq, total_eq]
    rfl
  apply Subtype.ext
  rw [gammaTilde, gamma_classOf, gamma_classOf, he]

end Langlands.Theta.WittGauss
