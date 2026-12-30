import Langlands.Stabilization.TwistedElliptic.ApproximationEmbeddings
import Mathlib.Tactic.LinearCombination

/-! # Equivariant archimedean approximation of scalar logarithms -/

noncomputable section

open NumberField
open scoped NumberField ComplexConjugate Classical

namespace Langlands.Stabilization.TwistedElliptic.Approximation.Arch

open Langlands.Global.AdelicFunctoriality Langlands.ClassFieldTheory.Global

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (F E : Type u) [Field F] [Field E] [NumberField E] [Algebra F E]

local notation "W" => InfinitePlace E
local notation "G" => E ≃ₐ[F] E
local notation "J" => ComplexEmbedding.conjugate
local notation "P" => (2 * (Real.pi : ℂ) * Complex.I)

abbrev perm (s : G) := infinitePlaceEquiv s.toRingEquiv

omit [NumberField E] in
theorem perm_mk (s : G) (i : Emb E) :
    perm F E s (InfinitePlace.mk i) = InfinitePlace.mk ((idx F E).move i s) := rfl

/-- Weak approximation with prescribed signs on real parts, including at complex places. -/
theorem sign_exists (w : W) : ∃ a : E, ∀ i : Emb E,
    0 < (if InfinitePlace.mk i = w then -i a else i a).re := by
  let U (v : W) : Set (InfiniteAdeleRing E) :=
    {x | 0 < (if v = w then -eval v.embedding x else eval v.embedding x).re}
  have ho : IsOpen (⋂ v, U v) := by
    apply isOpen_iInter_of_finite
    intro v
    apply isOpen_lt continuous_const
    apply Complex.continuous_re.comp
    by_cases h : v = w
    · simp only [ite_eq_left h]
      exact (cont_eval v.embedding).neg
    · simpa only [ite_eq_right h] using cont_eval v.embedding
  have hn : (⋂ v, U v).Nonempty := by
    refine ⟨fun v => if v = w then -1 else 1, Set.mem_iInter.mpr fun v => ?_⟩
    change 0 < (if v = w then -eval v.embedding _ else eval v.embedding _).re
    rw [eval_embedding]
    split <;> simp_all only [map_neg, map_one, neg_neg, Complex.one_re, zero_lt_one]
  obtain ⟨a,ha⟩ := (InfiniteAdeleRing.denseRange_algebraMap E).exists_mem_open ho hn
  refine ⟨a, fun i => ?_⟩
  have h := Set.mem_iInter.mp ha (InfinitePlace.mk i)
  simp only [U, Set.mem_ofPred_eq, eval_diag] at h
  rcases InfinitePlace.embedding_mk_eq i with e | e
  · rwa [e] at h
  · rw [e,ComplexEmbedding.conjugate_coe_eq] at h
    split at h <;> split <;> simp_all

/-- Average field elements additively. Every summand is in the required open
half-plane, so averaging preserves all the strict inequalities. -/
theorem equivariant_sign_exists [Fintype G] :
    ∃ a : W → Eˣ, (∀ s : G, ∀ w, s (a (perm F E s w) : E) = (a w : E)) ∧
      ∀ w (i : Emb E), 0 < (if InfinitePlace.mk i = w then -i (a w) else i (a w)).re := by
  choose b hb using sign_exists E
  let c (w : W) : E := ∑ s : G, s (b (perm F E s w))
  have hc (w : W) (i : Emb E) : 0 < (if InfinitePlace.mk i = w then -i (c w) else i (c w)).re := by
    have h (s : G) := hb (perm F E s w) ((idx F E).move i s)
    simp only [← perm_mk, Equiv.apply_eq_iff_eq] at h
    unfold c
    rw [map_sum]
    by_cases hw : InfinitePlace.mk i = w
    · simp only [ite_eq_left hw, ← Finset.sum_neg_distrib, Complex.re_sum] at h ⊢
      exact Finset.sum_pos (fun s _ => h s) Finset.univ_nonempty
    · simp only [ite_eq_right hw, Complex.re_sum] at h ⊢
      exact Finset.sum_pos (fun s _ => h s) Finset.univ_nonempty
  have hne (w : W) : c w ≠ 0 := by
    intro e
    have h := hc w w.embedding
    simp [e] at h
  refine ⟨fun w => Units.mk0 (c w) (hne w), ?_, hc⟩
  intro s w
  change s (c _) = c w
  unfold c
  rw [map_sum]
  exact Equiv.sum_comp (Equiv.mulLeft s) (fun t : G => t (b (perm F E t w)))

section
omit [NumberField E]

structure Signs where
  a : W → Eˣ
  equiv : ∀ s : G, ∀ w, s (a (perm F E s w) : E) = (a w : E)
  pos : ∀ w (i : Emb E), 0 < (if InfinitePlace.mk i = w then -i (a w) else i (a w)).re

variable {F E}

namespace Signs

variable (A : Signs F E)

def right (w : W) (i : Emb E) := if InfinitePlace.mk i = w then -i (A.a w) else i (A.a w)

def branch (w : W) (i : Emb E) := Complex.log (A.right w i) +
    (if InfinitePlace.mk i = w then (Real.pi : ℂ) * Complex.I else 0)

theorem exp_branch (w : W) (i : Emb E) : Complex.exp (A.branch w i) = i (A.a w) := by
  have h : A.right w i ≠ 0 := by
    intro e
    have k : 0 < (A.right w i).re := A.pos w i
    simp [e] at k
  rw [branch, Complex.exp_add, Complex.exp_log h]
  unfold right
  split <;> simp

theorem branch_defect (w : W) (i : Emb E) :
    A.branch w i - conj (A.branch w (J i)) = if InfinitePlace.mk i = w then P else 0 := by
  have h : A.right w (J i) = conj (A.right w i) := by
    simp only [right, InfinitePlace.mk_conjugate_eq, ComplexEmbedding.conjugate_coe_eq]
    split <;> simp
  have hn : (A.right w i).arg ≠ Real.pi := fun e =>
    (not_lt_of_ge (A.pos w i).le) (Complex.arg_eq_pi_iff.mp e).1
  rw [branch, branch, h, Complex.log_conj _ hn, map_add, InfinitePlace.mk_conjugate_eq]
  simp only [starRingEnd_apply, star_star]
  split <;> simp
  ring

theorem branch_move (w : W) (s : G) (i : Emb E) :
    A.branch (perm F E s w) ((idx F E).move i s) = A.branch w i := by
  have eq : (show Emb E from (idx F E).move i s) (A.a (perm F E s w)) = i (A.a w) :=
    congrArg i (A.equiv s w)
  simp only [branch, right, ← perm_mk, Equiv.apply_eq_iff_eq, eq]

end Signs

variable (F E)

/-- Logarithms whose exponentials are real, in the sense of conjugate coordinates. -/
def realLogs : Subgroup (idx F E).logs.V where
  carrier := {x | ∀ i : Emb E, Complex.exp (x i).toAdd = conj (Complex.exp (x (J i)).toAdd)}
  one_mem' := by intro i; exact Complex.exp_zero.trans (by rw [show ((1 : (idx F E).logs.V) (J i)).toAdd = 0 from rfl, Complex.exp_zero, map_one])
  mul_mem' := by
    intro x y hx hy i
    change Complex.exp ((x i).toAdd + (y i).toAdd) =
      conj (Complex.exp ((x (J i)).toAdd + (y (J i)).toAdd))
    rw [Complex.exp_add, Complex.exp_add, map_mul, hx i, hy i]
  inv_mem' := by
    intro x hx i
    change Complex.exp (-(x i).toAdd) = conj (Complex.exp (-(x (J i)).toAdd))
    rw [Complex.exp_neg, Complex.exp_neg, map_inv₀, hx i]

def Z : Coeff G where
  V := ↥(realLogs F E)
  act := {
    toFun s := (((idx F E).logs.act s).comp (realLogs F E).subtype).codRestrict
      (realLogs F E) (fun z i => z.property ((idx F E).move i s))
    map_one' := by apply MonoidHom.ext; intro x; apply Subtype.ext; exact DFunLike.congr_fun (map_one (idx F E).logs.act) x.val
    map_mul' := by intro s t; apply MonoidHom.ext; intro x; apply Subtype.ext; exact DFunLike.congr_fun (map_mul (idx F E).logs.act s t) x.val }

def incl : Arrow (Z F E) (idx F E).logs where
  toMonoidHom := (realLogs F E).subtype
  comm _ _ := rfl

variable {F E}

def val (x : (Z F E).V) (i : Emb E) : ℂ := (x.val i).toAdd

theorem exists_period (x : (Z F E).V) (i : Emb E) :
    ∃ n : ℤ, val x i - conj (val x (J i)) = (n : ℂ) * P := by
  apply Complex.exp_eq_one_iff.mp
  rw [Complex.exp_sub, Complex.exp_conj, show Complex.exp (val x i) = _ from x.property i]
  exact div_self (by simp [Complex.exp_ne_zero])

def period (x : (Z F E).V) (w : W) := (exists_period x w.embedding).choose

theorem period_eq (x : (Z F E).V) (i : Emb E) :
    val x i - conj (val x (J i)) = (period x (InfinitePlace.mk i) : ℂ) * P := by
  let n := period x (InfinitePlace.mk i)
  have h : val x (InfinitePlace.mk i).embedding - conj (val x (J (InfinitePlace.mk i).embedding)) =
      (n : ℂ) * P := (exists_period x _).choose_spec
  rcases InfinitePlace.embedding_mk_eq i with hi | hi
  · rw [hi] at h; exact h
  · have hh : J (J i) = i := by ext; simp
    rw [hi, hh] at h
    have e := congrArg (starRingEnd ℂ) h
    simp only [map_sub, map_mul, map_intCast, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, starRingEnd_self_apply] at e
    change _ = (n : ℂ) * P
    linear_combination -e

theorem period_unique (x : (Z F E).V) (w : W) (n : ℤ)
    (h : val x w.embedding - conj (val x (J w.embedding)) = (n : ℂ) * P) : period x w = n := by
  have hP : P ≠ 0 := by simp [Real.pi_ne_zero]
  exact Int.cast_injective (mul_right_cancel₀ hP (((exists_period x w.embedding).choose_spec).symm.trans h))

theorem period_one (w : W) : period (1 : (Z F E).V) w = 0 := by
  apply period_unique
  change (0 : ℂ) - conj 0 = _
  simp

theorem period_mul (x y : (Z F E).V) (w : W) : period (x*y) w = period x w + period y w := by
  apply period_unique
  have hx := period_eq x w.embedding
  have hy := period_eq y w.embedding
  rw [InfinitePlace.mk_embedding] at hx hy
  change val x _ + val y _ - conj (val x _ + val y _) = _
  rw [map_add, Int.cast_add, add_mul, ← hx, ← hy]
  abel

theorem period_move (x : (Z F E).V) (s : G) (w : W) :
    period ((Z F E).act s x) w = period x (perm F E s w) := by
  apply period_unique
  have h := period_eq x ((idx F E).move w.embedding s)
  rw [← perm_mk, InfinitePlace.mk_embedding] at h
  exact h

end

namespace Signs

variable {F E} (A : Signs F E)

def diag : Arrow (Z F E) (fieldUnits F E) where
  toFun x := ∏ w : W, (A.a w) ^ period x w
  map_one' := by simp [period_one]
  map_mul' := by intros; simp only [period_mul, zpow_add, Finset.prod_mul_distrib]
  comm s x := by
    change (∏ w : W, (A.a w) ^ period ((Z F E).act s x) w) =
      Units.map s.toAlgHom.toMonoidHom (∏ w : W, (A.a w) ^ period x w)
    rw [map_prod, ← Equiv.prod_comp (perm F E s) (fun w =>
      Units.map s.toAlgHom.toMonoidHom (A.a w ^ period x w))]
    apply Finset.prod_congr rfl
    intro w _
    rw [period_move, map_zpow, show Units.map s.toAlgHom.toMonoidHom (A.a (perm F E s w)) =
      A.a w from Units.ext (A.equiv s w)]

def correction (x : (Z F E).V) (i : Emb E) :=
  ∑ w : W, (period x w : ℂ) * A.branch w i

theorem exp_correction (x : (Z F E).V) (i : Emb E) :
    Complex.exp (A.correction x i) = i (A.diag.toMonoidHom x).val := by
  change _ = i ((∏ w : W, (A.a w) ^ period x w : Eˣ) : E)
  simp only [correction, Complex.exp_sum, Complex.exp_int_mul, exp_branch, Units.coe_prod,
    Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀]

theorem defect (x : (Z F E).V) (i : Emb E) :
    A.correction x i - conj (A.correction x (J i)) = val x i - conj (val x (J i)) := by
  rw [period_eq]
  unfold correction
  rw [map_sum, ← Finset.sum_sub_distrib]
  simp only [map_mul, map_intCast, ← mul_sub, branch_defect]
  simp

theorem correction_move (x : (Z F E).V) (s : G) (i : Emb E) :
    A.correction ((Z F E).act s x) i = A.correction x ((idx F E).move i s) := by
  unfold correction
  rw [← Equiv.sum_comp (perm F E s) (fun w =>
    (period x w : ℂ) * A.branch w ((idx F E).move i s))]
  simp only [branch_move, period_move]

def half : Arrow (Z F E) (idx F E).logs where
  toFun x i := Multiplicative.ofAdd ((val x i - A.correction x i) / 2)
  map_one' := by
    funext i
    change Multiplicative.ofAdd (((0 : ℂ) - A.correction (1 : (Z F E).V) i) / 2) = 1
    simp [correction,period_one]
  map_mul' x y := by
    funext i
    apply Multiplicative.toAdd.injective
    change (val x i + val y i - A.correction (x*y) i) / 2 =
      (val x i - A.correction x i) / 2 + (val y i - A.correction y i) / 2
    simp only [correction,period_mul,Int.cast_add,add_mul,Finset.sum_add_distrib]
    ring
  comm s x := by
    funext i
    change Multiplicative.ofAdd ((_ - A.correction ((Z F E).act s x) i) / 2) = _
    rw [A.correction_move]; rfl

def part : Arrow (Z F E) (idx F E).units where
  toMonoidHom := (idx F E).exp.toMonoidHom.comp A.half.toMonoidHom
  comm s x := by simp only [MonoidHom.comp_apply, Arrow.comm]

/-- Exponentiate the remaining conjugation-invariant logarithm by taking a
half and then its norm. -/
def splitting : Splitting (idx F E) (ideles F E) (fieldUnits F E) (infinity F E) (principal F E) where
  Z := Z F E
  incl := incl F E
  inj := Subtype.val_injective
  lift x y h := by
    refine ⟨⟨x,?_⟩, rfl⟩
    intro i
    have a : Complex.exp (x i).toAdd = eval i y.val.1 := congrArg Units.val (congrFun h i)
    have b : Complex.exp (x (J i)).toAdd = eval (J i) y.val.1 := congrArg Units.val (congrFun h (J i))
    rw [a,b,eval_conj]; exact (star_star _).symm
  diag := A.diag
  part := A.part
  norm := norm F E
  eq x := by
    rw [map_mul, show (infinity F E).toMonoidHom ((norm F E).toMonoidHom (A.part.toMonoidHom x)) =
      normAt F E (A.part.toMonoidHom x) from (norm_exists F E _).choose_spec.2]
    funext i
    apply Units.ext
    change Complex.exp (val x i) = eval i (algebraMap E (InfiniteAdeleRing E) (A.diag.toMonoidHom x).val) *
      (Complex.exp ((val x i - A.correction x i) / 2) *
        conj (Complex.exp ((val x (J i) - A.correction x (J i)) / 2)))
    rw [eval_diag, ← A.exp_correction, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add,
      map_div₀, map_sub, map_ofNat]
    congr 1
    linear_combination -(A.defect x i) / 2

end Signs
end Langlands.Stabilization.TwistedElliptic.Approximation.Arch
