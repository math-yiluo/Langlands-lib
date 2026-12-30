import Langlands.TraceFormula.GeometricKernel.UnipotentRoot

/-! # Jordan decomposition of rational points in characteristic zero -/

noncomputable section

universe w

open CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme GroupScheme.JordanComponents

section Matrix

variable {F : Type w} [Field F] {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Iterated forward differences of the sequence of powers of a matrix. -/
theorem fwdDiff_iter_matrix_pow (M : Matrix κ κ F) (m : ℕ) :
    (fwdDiff 1)^[m] (fun k : ℕ => M ^ k) = fun k => (M - 1) ^ m * M ^ k := by
  induction m with
  | zero => funext k; simp
  | succ m ih =>
    funext k
    rw [Function.iterate_succ_apply', ih]
    simp only [fwdDiff]
    rw [← mul_sub, pow_succ (M - 1), mul_assoc, sub_mul, one_mul, pow_succ']

/-- A matrix whose powers are the values at the natural numbers of one polynomial matrix
is unipotent. -/
theorem isNilpotent_sub_one_of_eval_pow {M : Matrix κ κ F} {Φ : Matrix κ κ F[X]}
    (h : ∀ k : ℕ, (aeval (k : F)).mapMatrix Φ = M ^ k) : IsNilpotent (M - 1) := by
  classical
  let n := (Finset.univ.sup fun p : κ × κ => (Φ p.1 p.2).natDegree) + 1
  refine ⟨n, ?_⟩
  have h0 := congrFun (fwdDiff_iter_matrix_pow M n) 0
  rw [fwdDiff_iter_eq_sum_shift] at h0
  simp only [pow_zero, mul_one, zero_add, smul_eq_mul] at h0
  rw [← h0]
  ext i j
  have hP : (Φ i j).natDegree < n := Nat.lt_succ_of_le
    (Finset.le_sup (f := fun p : κ × κ => (Φ p.1 p.2).natDegree) (Finset.mem_univ (i, j)))
  have hz := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP) 0
  rw [fwdDiff_iter_eq_sum_shift] at hz
  simp only [zero_add, nsmul_eq_mul, mul_one, Pi.zero_apply] at hz
  rw [Matrix.sum_apply, Matrix.zero_apply, ← hz]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, ← h k]
  simp [AlgHom.mapMatrix_apply, Matrix.map_apply, coe_aeval_eq_eval]

/-- **Uniqueness of the multiplicative Jordan decomposition of a matrix.** -/
theorem semisimple_eq_of_mul_unipotent [PerfectField F] {S U S' U' : Matrix κ κ F}
    (hS : Module.End.IsSemisimple (Matrix.toLin' S)) (hU : IsNilpotent (U - 1))
    (hSU : Commute S U) (hS' : Module.End.IsSemisimple (Matrix.toLin' S'))
    (hU' : IsNilpotent (U' - 1)) (hSU' : Commute S' U') (h : S * U = S' * U') : S = S' := by
  have key : ∀ {S U : Matrix κ κ F}, IsNilpotent (U - 1) → Commute S U →
      IsNilpotent (Matrix.toLin' (S * (U - 1))) ∧
        Commute (Matrix.toLin' (S * (U - 1))) (Matrix.toLin' S) := by
    intro S U hU hSU
    have hc : Commute S (U - 1) := hSU.sub_right (Commute.one_right S)
    exact ⟨(hc.isNilpotent_mul_left hU).map Matrix.toLinAlgEquiv',
      ((Commute.refl S).mul_left hc.symm).map Matrix.toLinAlgEquiv'⟩
  obtain ⟨hn, hc⟩ := key hU hSU
  obtain ⟨hn', hc'⟩ := key hU' hSU'
  have hsum : Matrix.toLin' (S * (U - 1)) + Matrix.toLin' S =
      Matrix.toLin' (S' * (U' - 1)) + Matrix.toLin' S' := by
    rw [← map_add, ← map_add, mul_sub, mul_one, sub_add_cancel, mul_sub, mul_one,
      sub_add_cancel, h]
  exact Matrix.toLin'.injective
    (Module.End.isNilpotent_isSemisimple_unique hn hS hn' hS' hc hc' hsum).2

end Matrix

section Points

variable {F : Type w} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Semisimplicity on all finite dimensional algebraic matrix representations. -/
def IsSemisimpleSection (s : rationalPoints G) : Prop :=
  ∀ (r : ℕ) (ρ : MatrixRepresentation G (Fin r)),
    Module.End.IsSemisimple (Matrix.toLin' (ρ.rationalMatrix s : Matrix (Fin r) (Fin r) F))

/-- A homomorphism maps unipotent points to unipotent points. -/
theorem IsUnipotentSection.map_of_hom {H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H)
    {u : rationalPoints G} (hu : IsUnipotentSection u) :
    IsUnipotentSection (rationalPoints.map f u) := by
  intro r ρ
  have h := hu r (ρ.restrict f)
  rwa [rationalMatrix_restrict, ← rationalPoints.map_apply] at h

/-- A homomorphism maps semisimple points to semisimple points. -/
theorem IsSemisimpleSection.map {H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H)
    {s : rationalPoints G} (hs : IsSemisimpleSection s) :
    IsSemisimpleSection (rationalPoints.map f s) := by
  intro r ρ
  have h := hs r (ρ.restrict f)
  rwa [rationalMatrix_restrict, ← rationalPoints.map_apply] at h

/-- Points with commuting semisimple and unipotent matrices in one injective representation
are determined by their product. -/
theorem semisimple_unipotent_unique_of_injective [PerfectField F] {n : ℕ}
    (ρ : MatrixRepresentation G (Fin n)) (hinj : Function.Injective ρ.rationalMatrix)
    {s u s' u' : rationalPoints G}
    (hs : Module.End.IsSemisimple
      (Matrix.toLin' (ρ.rationalMatrix s : Matrix (Fin n) (Fin n) F)))
    (hu : IsNilpotent ((ρ.rationalMatrix u : Matrix (Fin n) (Fin n) F) - 1))
    (hsu : s * u = u * s)
    (hs' : Module.End.IsSemisimple
      (Matrix.toLin' (ρ.rationalMatrix s' : Matrix (Fin n) (Fin n) F)))
    (hu' : IsNilpotent ((ρ.rationalMatrix u' : Matrix (Fin n) (Fin n) F) - 1))
    (hsu' : s' * u' = u' * s') (h : s * u = s' * u') : s = s' ∧ u = u' := by
  have hmat : ∀ a b : rationalPoints G, (ρ.rationalMatrix a : Matrix (Fin n) (Fin n) F) *
      ρ.rationalMatrix b = (ρ.rationalMatrix (a * b) : Matrix (Fin n) (Fin n) F) := by
    intro a b
    rw [map_mul, Units.val_mul]
  have hS : (ρ.rationalMatrix s : Matrix (Fin n) (Fin n) F) = ρ.rationalMatrix s' := by
    refine semisimple_eq_of_mul_unipotent hs hu ?_ hs' hu' ?_ ?_
    · change _ * _ = _ * _
      rw [hmat, hmat, hsu]
    · change _ * _ = _ * _
      rw [hmat, hmat, hsu']
    · rw [hmat, hmat, h]
  have hss : s = s' := hinj (Units.ext hS)
  refine ⟨hss, ?_⟩
  rw [hss] at h
  exact mul_left_cancel h

variable [CharZero F]

/-- A point that is unipotent in one closed embedding is unipotent in every representation. -/
theorem isUnipotentSection_of_isClosedSubgroup [IsAffineHom G.X.hom] {n : ℕ}
    (ρ : MatrixRepresentation G (Fin n)) (hρ : IsClosedSubgroup ρ) {u : rationalPoints G}
    (hu : IsNilpotent ((ρ.rationalMatrix u : Matrix (Fin n) (Fin n) F) - 1)) :
    IsUnipotentSection u := by
  have : Mono ρ.hom.hom := hρ.mono_overHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hinj := ρ.rationalMatrix_injective
  obtain ⟨Ψ, hΨu, hΨk, -⟩ := exists_powerFamily hu
  obtain ⟨y, hy⟩ := exists_affinePoint_of_specializations ρ hρ F[X]
    (fun k : ℕ => (aeval (k : F) : F[X] →ₐ[F] F))
    (fun b hb => UnipotentMatrix.polynomial_eq_zero_of_eval_natCast F b fun k => by
      simpa using hb k) hΨu.unit fun k => ⟨u ^ k, by
        rw [IsUnit.unit_spec, hΨk, map_pow, Units.val_pow_eq_pow_val]⟩
  have hspec : ∀ k : ℕ, specialize (aeval (k : F)) y = u ^ k := by
    intro k
    apply hinj
    apply Units.ext
    rw [rationalMatrix_specialize, hy, IsUnit.unit_spec, hΨk, map_pow, Units.val_pow_eq_pow_val]
  intro r ρ'
  refine isNilpotent_sub_one_of_eval_pow
    (Φ := (ρ'.affineMatrix (CommAlgCat.of F F[X]) y : Matrix (Fin r) (Fin r) F[X])) fun k => ?_
  rw [← rationalMatrix_specialize, hspec, map_pow, Units.val_pow_eq_pow_val]

/-- Uniqueness of the Jordan decomposition of a rational point. -/
theorem semisimple_unipotent_unique [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {s u s' u' : rationalPoints G} (hs : IsSemisimpleSection s) (hu : IsUnipotentSection u)
    (hsu : s * u = u * s) (hs' : IsSemisimpleSection s') (hu' : IsUnipotentSection u')
    (hsu' : s' * u' = u' * s') (h : s * u = s' * u') : s = s' ∧ u = u' := by
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement.{w} F G inferInstance inferInstance
  have : Mono ρ.hom.hom := hρ.mono_overHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  exact semisimple_unipotent_unique_of_injective ρ ρ.rationalMatrix_injective (hs n ρ) (hu n ρ)
    hsu (hs' n ρ) (hu' n ρ) hsu' h

/-- **Jordan decomposition of a rational point** over an algebraically closed field of
characteristic zero. -/
theorem exists_semisimple_mul_unipotent_point [IsAlgClosed F] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (g : rationalPoints G) :
    ∃ s u : rationalPoints G, s * u = g ∧ s * u = u * s ∧ IsSemisimpleSection s ∧
      IsUnipotentSection u := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨N, ρ, hρ⟩ := affineLinearEmbeddingStatement.{w} F G inferInstance inferInstance
  have : Mono ρ.hom.hom := hρ.mono_overHom
  have hinj := ρ.rationalMatrix_injective
  obtain ⟨S, U, Φ, hSU, hcomm, hU, hΦ, hΦev⟩ :=
    exists_expPoly_matrix (ρ.rationalMatrix g : Matrix (Fin N) (Fin N) F) (Units.isUnit _)
  have hpow : ∀ k : ℕ, (expEval F k (k : F)).mapMatrix Φ =
      (ρ.rationalMatrix g : Matrix (Fin N) (Fin N) F) ^ k := by
    intro k
    rw [hΦev, ← hcomm.mul_pow, hSU]
  obtain ⟨yG, hyG⟩ := exists_expPoly_point ρ hρ g Φ hΦ hpow
  have hpt : ∀ a n : ℕ, (ρ.rationalMatrix (specialize (expEval F a (n : F)) yG) :
      Matrix (Fin N) (Fin N) F) = S ^ a * U ^ n := by
    intro a n
    rw [rationalMatrix_specialize, hyG, hΦev]
  have hpt0 : ∀ a : ℕ, (ρ.rationalMatrix (specialize (expEval F a 0) yG) :
      Matrix (Fin N) (Fin N) F) = S ^ a := by
    intro a
    simpa using hpt a 0
  obtain ⟨s, hs, hss⟩ : ∃ s : rationalPoints G,
      (ρ.rationalMatrix s : Matrix (Fin N) (Fin N) F) = S ∧ IsSemisimpleSection s := by
    refine ⟨specialize (expEval F 1 0) yG, by rw [hpt0, pow_one], fun n ρ' => ?_⟩
    refine isSemisimple_of_expEval_pow
      (ρ'.affineMatrix (CommAlgCat.of F (ExpPolyAlgebra F)) yG :
        Matrix (Fin n) (Fin n) (ExpPolyAlgebra F)) _ fun a => ?_
    have hsa : specialize (expEval F a 0) yG = specialize (expEval F 1 0) yG ^ a := by
      apply hinj
      apply Units.ext
      rw [hpt0, map_pow, Units.val_pow_eq_pow_val, hpt0, pow_one]
    have h := rationalMatrix_specialize ρ' (expEval F a 0) yG
    rw [hsa, map_pow, Units.val_pow_eq_pow_val] at h
    exact h.symm
  obtain ⟨u, hu⟩ : ∃ u : rationalPoints G, (ρ.rationalMatrix u : Matrix (Fin N) (Fin N) F) = U :=
    ⟨specialize (expEval F 0 ((1 : ℕ) : F)) yG, by rw [hpt, pow_zero, pow_one, one_mul]⟩
  refine ⟨s, u, ?_, ?_, hss, isUnipotentSection_of_isClosedSubgroup ρ hρ (by rw [hu]; exact hU)⟩
  · apply hinj
    apply Units.ext
    rw [map_mul, Units.val_mul, hs, hu, hSU]
  · apply hinj
    apply Units.ext
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hs, hu, hcomm.eq]

end Points

end Langlands.TraceFormula.GeometricKernel
