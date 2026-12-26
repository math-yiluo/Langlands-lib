import Langlands.GroupScheme.Rational.CyclicWeightCoordinates
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Positive graded polynomial changes of radical coordinates -/

noncomputable section

open MvPolynomial Matrix
open scoped Classical

namespace Langlands.TraceFormula.GeometricKernel

/-- A polynomial self-map preserving positive weights, with its grading. -/
structure GradedPolynomial (k ι : Type*) [Field k] where
  weight : ι → ℕ
  pos : ∀ i, 0 < weight i
  poly : ι → MvPolynomial ι k
  homogeneous : ∀ i, (poly i).IsWeightedHomogeneous weight (weight i)

namespace GradedPolynomial

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
  (P : GradedPolynomial k ι) {A : Type*} [CommRing A] [Algebra k A]

/-- Evaluation in the indicated coefficient algebra. -/
def apply (x : ι → A) (i : ι) : A := aeval x (P.poly i)

/-- The linear terms, grouped by weight. -/
def linear : Matrix ι ι k := fun i j =>
  if P.weight j = P.weight i then (P.poly i).coeff (Finsupp.single j 1) else 0

omit [Fintype ι] [DecidableEq ι] in
theorem linear_zero {i j : ι} (hne : P.weight j ≠ P.weight i) : P.linear i j = 0 :=
  ite_eq_right hne

theorem apply_of_vanish (x : ι → A) (i : ι) (h : ∀ j, P.weight j < P.weight i → x j = 0) :
    P.apply x i = ((P.linear.map (algebraMap k A)).mulVec x) i := by
  unfold apply
  rw [GroupScheme.Corepresented.aeval_eq_sum_of_isWeightedHomogeneous P.pos (P.pos i)
    (P.homogeneous i) h,Finset.sum_filter]
  change _ = ∑ j, algebraMap k A (P.linear i j) * x j
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases e : P.weight j = P.weight i <;> simp [linear,e]

omit [Fintype ι] [DecidableEq ι] in
private theorem apply_sub (x y : ι → A) (i : ι)
    (h : ∀ j, P.weight j < P.weight i → x j = y j) :
    P.apply x i - P.apply y i = P.apply (x - y) i := by
  unfold apply
  rw [(P.poly i).as_sum,map_sum,map_sum,map_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hw := P.homogeneous i (mem_support_iff.mp hμ)
  by_cases hl : ∀ j ∈ μ.support, P.weight j < P.weight i
  · have hne : μ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hw
      exact (P.pos i).ne hw
    obtain ⟨j,hj⟩ := Finsupp.support_nonempty_iff.mpr hne
    rw [aeval_monomial,aeval_monomial,aeval_monomial]
    have he : μ.prod (fun j n => x j ^ n) = μ.prod (fun j n => y j ^ n) := by
      exact Finset.prod_congr rfl fun a ha => congrArg (fun t : A => t ^ μ a) (h a (hl a ha))
    rw [he,sub_self,eq_comm]
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero hj
    change (x j - y j) ^ μ j = 0
    rw [h j (hl _ hj),sub_self,zero_pow (Finsupp.mem_support_iff.mp hj)]
  · push Not at hl
    obtain ⟨j,hj,hij⟩ := hl
    have he := Langlands.Algebra.GradedFormallySmooth.eq_single_of_weight_le P.pos
      (Finsupp.mem_support_iff.mp hj) (hw.le.trans hij)
    subst μ
    rw [← C_mul_X_eq_monomial,map_mul,map_mul,map_mul,aeval_C,aeval_C,aeval_C,
      aeval_X,aeval_X,aeval_X,Pi.sub_apply,mul_sub]

/-- Subtracting the linear part leaves a function of strictly smaller weights. -/
theorem triangular (x y : ι → A) (i : ι) (h : ∀ j, P.weight j < P.weight i → x j = y j) :
    P.apply x i - ((P.linear.map (algebraMap k A)).mulVec x) i =
      P.apply y i - ((P.linear.map (algebraMap k A)).mulVec y) i := by
  have he := P.apply_sub x y i h
  rw [P.apply_of_vanish (x-y) i (fun j hj => sub_eq_zero.mpr (h j hj)),mulVec_sub,
    Pi.sub_apply] at he
  rw [sub_eq_iff_eq_add.mp he]
  abel

/-- The block at one degree, extended by the identity on the other coordinates. -/
def block (r : ℕ) : Matrix ι ι k := fun i j =>
  if P.weight i = r then P.linear i j else (1 : Matrix ι ι k) i j

theorem block_mulVec (r : ℕ) (x : ι → A) (i : ι) :
    ((P.block r).map (algebraMap k A) *ᵥ x) i =
      if P.weight i = r then (P.linear.map (algebraMap k A) *ᵥ x) i else x i := by
  by_cases he : P.weight i = r
  · rw [ite_eq_left he]
    simp only [mulVec,dotProduct,Matrix.map_apply,block,ite_eq_left he]
  · rw [ite_eq_right he]
    simp [mulVec,dotProduct,Matrix.map_apply,block,he,Matrix.one_apply]

omit [DecidableEq ι] in
theorem linear_congr (x y : ι → A) (i : ι) (h : ∀ j, P.weight j = P.weight i → x j = y j) :
    (P.linear.map (algebraMap k A) *ᵥ x) i = (P.linear.map (algebraMap k A) *ᵥ y) i := by
  unfold mulVec dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases he : P.weight j = P.weight i
  · rw [h j he]
  · simp [P.linear_zero he]

theorem eq_of_block (r : ℕ) (hr : IsUnit ((P.block r).map (algebraMap k A)))
    (x y : ι → A) (h : ∀ i, P.weight i = r →
      (P.linear.map (algebraMap k A) *ᵥ x) i = (P.linear.map (algebraMap k A) *ᵥ y) i)
    (i : ι) (hi : P.weight i = r) : x i = y i := by
  let v (j : ι) := if P.weight j = r then x j else y j
  have hv : v = y := by
    apply Matrix.mulVec_injective_of_isUnit hr
    funext j
    rw [block_mulVec,block_mulVec]
    split_ifs with hj
    · exact (P.linear_congr v x j (fun l hl => ite_eq_left (hl.trans hj))).trans (h j hj)
    · exact ite_eq_right hj
  simpa only [v,ite_eq_left hi] using congrFun hv i

private theorem lower_vanish (r : ℕ)
    (hu : ∀ l < r, IsUnit ((P.block l).map (algebraMap k k)))
    (x : ι → k) (hx : ∀ i, P.weight i < r → P.apply x i = 0) :
    ∀ i, P.weight i < r → x i = 0 := by
  suffices ∀ l < r, ∀ i, P.weight i = l → x i = 0 from fun i hi => this _ hi i rfl
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro hl
    apply P.eq_of_block l (hu l hl) x 0
    intro i hi
    rw [← P.apply_of_vanish x i (fun j hj => ih _ (hj.trans_eq hi)
      ((hj.trans_eq hi).trans hl) j rfl), mulVec_zero, hx i (hi ▸ hl), Pi.zero_apply]

/-- Surjectivity over the ground field forces invertibility on every grade. -/
theorem block_isUnit (hs : Function.Surjective (P.apply (A := k))) (r : ℕ) :
    IsUnit (P.block r) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have hmap (l : ℕ) : (P.block l).map (algebraMap k k) = P.block l := by ext; simp
    rw [← hmap r]
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    intro y
    obtain ⟨x,hx⟩ := hs (fun i => if P.weight i = r then y i else 0)
    have hv := P.lower_vanish r (fun l hl => by rw [hmap]; exact ih l hl) x (by
      intro i hi
      rw [hx]
      exact ite_eq_right hi.ne)
    let z (j : ι) := if P.weight j = r then x j else y j
    refine ⟨z,funext fun i => ?_⟩
    rw [block_mulVec]
    split_ifs with hi
    · rw [P.linear_congr z x i (fun j hj => ite_eq_left (hj.trans hi)),
        ← P.apply_of_vanish x i (fun j hj => hv j (hj.trans_eq hi)),hx]
      exact ite_eq_left hi
    · exact ite_eq_right hi

/-- Invertibility of the full linear term. -/
theorem linear_isUnit (hs : Function.Surjective (P.apply (A := k))) : IsUnit P.linear := by
  have hmap (B : Matrix ι ι k) : B.map (algebraMap k k) = B := by ext; simp
  rw [← hmap P.linear]
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  funext i
  exact P.eq_of_block (P.weight i) (by rw [hmap]; exact P.block_isUnit hs _) x y
    (fun j _ => congrFun h j) i rfl

end GradedPolynomial
end Langlands.TraceFormula.GeometricKernel
