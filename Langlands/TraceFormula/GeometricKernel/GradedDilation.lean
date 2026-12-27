import Langlands.TraceFormula.GeometricKernel.GradedPolynomial

/-! # Recognizing graded polynomial maps by dilation -/

noncomputable section

open MvPolynomial CategoryTheory
open scoped Classical

universe u

namespace Langlands.TraceFormula.GeometricKernel.GradedPolynomial

variable {ι k : Type u} [Field k] (d : ι → ℕ)

/-- Dilation by two in coordinates with degrees `d`. -/
def dilate {A : Type*} [CommRing A] (x : ι → A) (i : ι) : A := (2 : A) ^ d i * x i

private theorem eval_dilate_monomial (m : ι →₀ ℕ) (a : k) :
    aeval (dilate d X) (monomial m a) =
      C ((2 : k) ^ Finsupp.weight d m) * monomial m a := by
  rw [aeval_monomial, monomial_eq]
  change C a * _ = _
  have h : (m.prod fun i n => (dilate d (X (R := k)) i) ^ n) =
      C ((2 : k) ^ Finsupp.weight d m) * (m.prod fun i n => (X i) ^ n) := by
    simp only [dilate, mul_pow, Finsupp.prod, Finset.prod_mul_distrib, Finsupp.weight_apply,
      Finsupp.sum, smul_eq_mul, map_pow, map_ofNat, Finset.prod_pow_eq_pow_sum, ← pow_mul]
    congr 2
    exact Finset.sum_congr rfl (fun _ _ => Nat.mul_comm _ _)
  rw [h, mul_left_comm]

theorem coeff_dilate (p : MvPolynomial ι k) (m : ι →₀ ℕ) :
    (aeval (dilate d X) p).coeff m = (2 : k) ^ Finsupp.weight d m * p.coeff m := by
  induction p using MvPolynomial.induction_on' with
  | monomial n a =>
    rw [eval_dilate_monomial, coeff_C_mul, coeff_monomial]
    split_ifs with h
    · rw [h]
    · simp
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, mul_add]

variable [CharZero k]

theorem isWeightedHomogeneous_of_dilate {p : MvPolynomial ι k} {r : ℕ}
    (h : aeval (dilate d X) p = C ((2 : k) ^ r) * p) : p.IsWeightedHomogeneous d r := by
  intro m hm
  have he := congrArg (fun q : MvPolynomial ι k => q.coeff m) h
  change (aeval (dilate d X) p).coeff m = (C ((2 : k) ^ r) * p).coeff m at he
  rw [coeff_dilate, coeff_C_mul] at he
  have he' : (2 : ℕ) ^ Finsupp.weight d m = 2 ^ r := by
    exact_mod_cast mul_right_cancel₀ hm he
  exact (pow_right_strictMono₀ (show 1 < (2 : ℕ) by decide)).injective he'

/-- A natural coordinate operation commuting with weighted dilation. -/
structure DilationMap (k ι : Type u) [Field k] (d : ι → ℕ) where
  op : ∀ A : CommAlgCat.{u} (CommRingCat.of k), (ι → A) → (ι → A)
  natural : ∀ {A B : CommAlgCat.{u} (CommRingCat.of k)} (f : A ⟶ B) (x : ι → A),
    op B (fun i => f.hom (x i)) = fun i => f.hom (op A x i)
  scale : ∀ (A : CommAlgCat.{u} (CommRingCat.of k)) (x : ι → A),
    op A (dilate d x) = dilate d (op A x)

namespace DilationMap
variable {d} (T : DilationMap k ι d)

/-- The polynomials obtained at the universal point. -/
def poly : ι → MvPolynomial ι k := T.op (CommAlgCat.of _ (MvPolynomial ι k)) X

omit [CharZero k] in
theorem aeval_poly (A : CommAlgCat.{u} (CommRingCat.of k)) (x : ι → A) (i : ι) :
    aeval x (T.poly i) = T.op A x i := by
  let B := CommAlgCat.of (CommRingCat.of k) (MvPolynomial ι k)
  let f : B ⟶ A := CommAlgCat.ofHom (aeval x : MvPolynomial ι k →ₐ[k] A)
  have he : (fun j => f.hom (X j)) = x := funext fun j => aeval_X x j
  have h := T.natural f X
  rw [he] at h
  exact congrFun h.symm i

/-- Positive degrees turn a dilation-compatible operation into a graded polynomial map. -/
def graded (hd : ∀ i, 0 < d i) : GradedPolynomial k ι where
  weight := d
  pos := hd
  poly := T.poly
  homogeneous i := by
    apply isWeightedHomogeneous_of_dilate
    let B := CommAlgCat.of (CommRingCat.of k) (MvPolynomial ι k)
    rw [T.aeval_poly B, T.scale, dilate, map_pow, map_ofNat]
    rfl

theorem graded_apply (hd : ∀ i, 0 < d i) (A : CommAlgCat.{u} (CommRingCat.of k)) (x : ι → A) :
    (T.graded hd).apply x = T.op A x := funext (T.aeval_poly A x)

end DilationMap
end Langlands.TraceFormula.GeometricKernel.GradedPolynomial
