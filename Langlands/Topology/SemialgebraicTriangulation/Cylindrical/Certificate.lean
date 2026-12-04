import Langlands.Topology.SemialgebraicTriangulation.Cylindrical.Fibre

/-! # Polynomial certificates for the number of distinct complex roots -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Topology.SemialgebraicTriangulation.Cylindrical

open Polynomial Matrix

section General

variable {A : Type*} [CommRing A]

/-- The coefficient matrix of the linear map `(u, v) ↦ u * f + v * f'` on pairs of polynomials of
degree at most `s`, keeping the coefficients of index `< R`. -/
def certMat (f : A[X]) (s R : ℕ) : Matrix (Fin R) (Fin (s + 1) ⊕ Fin (s + 1)) A :=
  Matrix.of fun i j => Sum.elim (fun a : Fin (s + 1) => (X ^ (a : ℕ) * f).coeff i)
    (fun b : Fin (s + 1) => (X ^ (b : ℕ) * derivative f).coeff i) j

lemma certMat_map {B : Type*} [CommRing B] (φ : A →+* B) (f : A[X]) (s R : ℕ) :
    (certMat f s R).map φ = certMat (f.map φ) s R := by
  ext i j
  rcases j with a | b
  · simp [certMat, coeff_X_pow_mul', apply_ite φ, coeff_map]
  · simp [certMat, coeff_X_pow_mul', apply_ite φ, coeff_map, derivative_map]

/-- The polynomial with coefficient vector `w`. -/
def polyOf {s : ℕ} (w : Fin (s + 1) → A) : A[X] :=
  ∑ a : Fin (s + 1), C (w a) * X ^ (a : ℕ)

lemma coeff_polyOf {s : ℕ} (w : Fin (s + 1) → A) (a : Fin (s + 1)) :
    (polyOf w).coeff a = w a := by
  simp only [polyOf, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp only [ite_eq_right_iff]
    exact fun h => absurd (Fin.ext h).symm hb
  · simp

lemma natDegree_polyOf_le {s : ℕ} (w : Fin (s + 1) → A) : (polyOf w).natDegree ≤ s :=
  natDegree_sum_le_of_forall_le _ _ fun a _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp a.isLt)

lemma polyOf_coeff {s : ℕ} {p : A[X]} (hp : p.natDegree ≤ s) :
    polyOf (fun a : Fin (s + 1) => p.coeff a) = p := by
  ext k
  by_cases hk : k ≤ s
  · have := coeff_polyOf (fun a : Fin (s + 1) => p.coeff a) ⟨k, by omega⟩
    simpa using this
  · have h1 : p.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : (polyOf (fun a : Fin (s + 1) => p.coeff a)).coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_polyOf_le _) (by omega))
    rw [h1, h2]

lemma polyOf_eq_zero_iff {s : ℕ} (w : Fin (s + 1) → A) : polyOf w = 0 ↔ w = 0 := by
  constructor
  · intro h
    funext a
    rw [← coeff_polyOf w a, h, coeff_zero]
    rfl
  · rintro rfl
    simp [polyOf]

lemma mulVec_certMat (f : A[X]) (s R : ℕ) (w : Fin (s + 1) ⊕ Fin (s + 1) → A) (i : Fin R) :
    (certMat f s R *ᵥ w) i =
      (polyOf (w ∘ Sum.inl) * f + polyOf (w ∘ Sum.inr) * derivative f).coeff i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, certMat, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, polyOf, Finset.sum_mul, coeff_add, finsetSum_coeff,
    Function.comp_apply, mul_assoc, coeff_C_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun a _ => mul_comm _ _

end General

section Field

variable {K : Type*} [Field K] [DecidableEq K]

lemma exists_ker_certMat_iff (f : K[X]) {s R : ℕ} (hR : f.natDegree + s < R) :
    (∃ w ≠ 0, certMat f s R *ᵥ w = 0) ↔
      ∃ u v : K[X], u.natDegree ≤ s ∧ v.natDegree ≤ s ∧ (u ≠ 0 ∨ v ≠ 0) ∧
        u * f + v * derivative f = 0 := by
  constructor
  · rintro ⟨w, hw, hMw⟩
    refine ⟨polyOf (w ∘ Sum.inl), polyOf (w ∘ Sum.inr), natDegree_polyOf_le _,
      natDegree_polyOf_le _, ?_, ?_⟩
    · by_contra h
      push Not at h
      rw [polyOf_eq_zero_iff, polyOf_eq_zero_iff] at h
      apply hw
      funext j
      rcases j with a | b
      · exact congr_fun h.1 a
      · exact congr_fun h.2 b
    · have hdeg : (polyOf (w ∘ Sum.inl) * f + polyOf (w ∘ Sum.inr) * derivative f).natDegree ≤
          s + f.natDegree := by
        refine natDegree_add_le_of_degree_le ?_ ?_
        · exact natDegree_mul_le.trans (add_le_add (natDegree_polyOf_le _) le_rfl)
        · exact natDegree_mul_le.trans (add_le_add (natDegree_polyOf_le _)
            ((natDegree_derivative_le f).trans (Nat.sub_le _ _)))
      ext k
      rw [coeff_zero]
      by_cases hk : k < R
      · have := congr_fun hMw ⟨k, hk⟩
        rw [mulVec_certMat] at this
        simpa using this
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rintro ⟨u, v, hu, hv, huv, h⟩
    refine ⟨Sum.elim (fun a : Fin (s + 1) => u.coeff a) (fun b : Fin (s + 1) => v.coeff b),
      ?_, ?_⟩
    · intro hw
      have h1 : (fun a : Fin (s + 1) => u.coeff a) = 0 :=
        funext fun a => by simpa using congr_fun hw (Sum.inl a)
      have h2 : (fun b : Fin (s + 1) => v.coeff b) = 0 :=
        funext fun b => by simpa using congr_fun hw (Sum.inr b)
      rw [← polyOf_eq_zero_iff, polyOf_coeff hu] at h1
      rw [← polyOf_eq_zero_iff, polyOf_coeff hv] at h2
      rcases huv with h' | h'
      · exact h' h1
      · exact h' h2
    · funext i
      rw [mulVec_certMat]
      have e1 : (Sum.elim (fun a : Fin (s + 1) => u.coeff a) (fun b : Fin (s + 1) => v.coeff b)) ∘
          Sum.inl = fun a : Fin (s + 1) => u.coeff a := rfl
      have e2 : (Sum.elim (fun a : Fin (s + 1) => u.coeff a) (fun b : Fin (s + 1) => v.coeff b)) ∘
          Sum.inr = fun b : Fin (s + 1) => v.coeff b := rfl
      rw [e1, e2, polyOf_coeff hu, polyOf_coeff hv, h]
      simp

/-- Over an algebraically closed field of characteristic zero, a nonzero `f` has at most `s`
distinct roots if and only if `u * f + v * f' = 0` for some nonzero pair of polynomials of degree
at most `s`. -/
lemma exists_rel_iff_card_roots_le [IsAlgClosed K] [CharZero K] {f : K[X]} (hf : f ≠ 0)
    (s : ℕ) :
    (∃ u v : K[X], u.natDegree ≤ s ∧ v.natDegree ≤ s ∧ (u ≠ 0 ∨ v ≠ 0) ∧
        u * f + v * derivative f = 0) ↔ f.roots.toFinset.card ≤ s := by
  constructor
  · rintro ⟨u, v, -, hv, huv, h⟩
    have hv0 : v ≠ 0 := by
      rintro rfl
      rw [zero_mul, add_zero, mul_eq_zero] at h
      rcases h with h | h
      · rcases huv with h' | h'
        · exact h' h
        · exact h' rfl
      · exact hf h
    have hdvd : f ∣ derivative f * v := ⟨-u, by linear_combination h⟩
    have hsub : f.roots.toFinset ⊆ v.roots.toFinset := by
      intro a ha
      rw [Multiset.mem_toFinset, mem_roots hf] at ha
      rw [Multiset.mem_toFinset, mem_roots hv0]
      exact isRoot_of_isRoot_of_dvd_derivative_mul hf hdvd ha
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' v).trans hv))
  · intro hN
    set v : K[X] := ∏ a ∈ f.roots.toFinset, (X - C a) with hvdef
    have hvmon : v.Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a
    have hv0 : v ≠ 0 := hvmon.ne_zero
    have hvdeg : v.natDegree = f.roots.toFinset.card := by
      rw [hvdef]
      exact natDegree_finsetProd_X_sub_C_eq_card _ id
    have hroot : ∀ x, f.IsRoot x → v.IsRoot x := by
      intro x hx
      rw [IsRoot, hvdef, eval_prod]
      exact Finset.prod_eq_zero (Multiset.mem_toFinset.mpr ((mem_roots hf).mpr hx)) (by simp)
    obtain ⟨g, hg⟩ := (isRoot_of_isRoot_iff_dvd_derivative_mul hf).mp hroot
    refine ⟨-g, v, ?_, by omega, Or.inr hv0, by linear_combination hg⟩
    rw [natDegree_neg]
    by_cases hg0 : g = 0
    · rw [hg0, natDegree_zero]
      exact Nat.zero_le _
    · have h1 := natDegree_mul hf hg0
      have h2 : (derivative f * v).natDegree ≤ (derivative f).natDegree + v.natDegree :=
        natDegree_mul_le
      have h3 := natDegree_derivative_le f
      have hfpos : 0 < f.natDegree := by
        by_contra h0
        push Not at h0
        have : derivative f = 0 := derivative_of_natDegree_zero (by omega)
        rw [this, zero_mul] at hg
        exact mul_ne_zero hf hg0 hg.symm
      rw [hg] at h2
      omega

end Field

lemma exists_ker_real_iff_complex {m k : Type*} [Fintype k] (M : Matrix m k ℝ) :
    (∃ w ≠ 0, M *ᵥ w = 0) ↔ ∃ w ≠ 0, M.map Complex.ofRealHom *ᵥ w = 0 := by
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨Complex.ofRealHom ∘ w, ?_, ?_⟩
    · intro h0
      apply hw
      funext j
      have := congr_fun h0 j
      simpa using this
    · funext i
      rw [← RingHom.map_mulVec, h]
      simp
  · rintro ⟨w, hw, h⟩
    have hre : M *ᵥ (fun j => (w j).re) = 0 := by
      funext i
      have := congr_arg Complex.re (congr_fun h i)
      simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using this
    have him : M *ᵥ (fun j => (w j).im) = 0 := by
      funext i
      have := congr_arg Complex.im (congr_fun h i)
      simpa [Matrix.mulVec, dotProduct, Complex.im_sum] using this
    by_cases h0 : (fun j => (w j).re) = 0
    · refine ⟨fun j => (w j).im, ?_, him⟩
      intro h1
      apply hw
      funext j
      exact Complex.ext (congr_fun h0 j) (congr_fun h1 j)
    · exact ⟨_, h0, hre⟩

lemma exists_ker_iff_det_gram {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (M : Matrix m k ℝ) : (∃ w ≠ 0, M *ᵥ w = 0) ↔ (Mᵀ * M).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  have key : ∀ w, (Mᵀ * M) *ᵥ w = 0 ↔ M *ᵥ w = 0 := fun w => by
    have := Matrix.ker_mulVecLin_transpose_mul_self M
    rw [SetLike.ext_iff] at this
    simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using this w
  simp_rw [key]

variable {n : ℕ}

/-- The number of distinct complex roots of the specialization of `F` at `x`. -/
def nroots (x : Fin n → ℝ) (F : (MvPolynomial (Fin n) ℝ)[X]) : ℕ :=
  ((spec x F).map Complex.ofRealHom).roots.toFinset.card

/-- The Gram determinant of the coefficient matrix `certMat F s (deg F + s + 1)`: a polynomial in
the base variables vanishing exactly where the specialization has at most `s` distinct complex
roots (`eval_cert_eq_zero_iff`). -/
def cert (F : (MvPolynomial (Fin n) ℝ)[X]) (s : ℕ) : MvPolynomial (Fin n) ℝ :=
  ((certMat F s (F.natDegree + s + 1))ᵀ * certMat F s (F.natDegree + s + 1)).det

lemma eval_cert (F : (MvPolynomial (Fin n) ℝ)[X]) (s : ℕ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (cert F s) =
      ((certMat (spec x F) s (F.natDegree + s + 1))ᵀ *
        certMat (spec x F) s (F.natDegree + s + 1)).det := by
  rw [cert, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.transpose_map,
    certMat_map]

lemma eval_cert_eq_zero_iff {F : (MvPolynomial (Fin n) ℝ)[X]} (hF : LcConst F) (s : ℕ)
    (x : Fin n → ℝ) : MvPolynomial.eval x (cert F s) = 0 ↔ nroots x F ≤ s := by
  rw [eval_cert, ← exists_ker_iff_det_gram, exists_ker_real_iff_complex, certMat_map,
    exists_ker_certMat_iff, nroots, exists_rel_iff_card_roots_le]
  · exact (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr (hF.spec_ne_zero x)
  · rw [natDegree_map_eq_of_injective Complex.ofRealHom.injective, hF.natDegree_spec]
    omega

lemma nroots_le (F : (MvPolynomial (Fin n) ℝ)[X]) (hF : LcConst F) (x : Fin n → ℝ) :
    nroots x F ≤ F.natDegree := by
  rw [nroots, ← hF.natDegree_spec x,
    ← natDegree_map_eq_of_injective Complex.ofRealHom.injective (spec x F)]
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

lemma nroots_eq_of_cert {F : (MvPolynomial (Fin n) ℝ)[X]} (hF : LcConst F) {x y : Fin n → ℝ}
    (h : ∀ s ≤ F.natDegree,
      (MvPolynomial.eval x (cert F s) = 0 ↔ MvPolynomial.eval y (cert F s) = 0)) :
    nroots x F = nroots y F := by
  apply le_antisymm
  · exact (eval_cert_eq_zero_iff hF _ x).mp
      ((h _ (nroots_le F hF y)).mpr ((eval_cert_eq_zero_iff hF _ y).mpr le_rfl))
  · exact (eval_cert_eq_zero_iff hF _ y).mp
      ((h _ (nroots_le F hF x)).mp ((eval_cert_eq_zero_iff hF _ x).mpr le_rfl))

end Langlands.Topology.SemialgebraicTriangulation.Cylindrical
