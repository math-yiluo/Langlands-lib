import Langlands.TraceFormula.GeometricKernel.Classes
import Langlands.GroupScheme.JordanComponentsProof

/-! # Unipotent roots of unipotent rational points in characteristic zero -/

noncomputable section

universe w

open CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme GroupScheme.JordanComponents

section Matrix

variable {F : Type w} [Field F] [CharZero F] {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Two polynomial matrices agreeing at every natural number are equal. -/
theorem matrix_eq_of_eval_natCast {Φ Ψ : Matrix κ κ F[X]}
    (h : ∀ k : ℕ, (aeval (k : F)).mapMatrix Φ = (aeval (k : F)).mapMatrix Ψ) : Φ = Ψ := by
  refine Matrix.ext fun i j => ?_
  rw [← sub_eq_zero]
  refine UnipotentMatrix.polynomial_eq_zero_of_eval_natCast F (R := F) _ fun k => ?_
  have hk := congrFun (congrFun (h k) i) j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, coe_aeval_eq_eval] at hk
  rw [eval_sub, hk, sub_self]

omit [CharZero F] in
/-- A power of a unipotent matrix is unipotent. -/
theorem isNilpotent_pow_sub_one {M : Matrix κ κ F} (hM : IsNilpotent (M - 1)) (k : ℕ) :
    IsNilpotent (M ^ k - 1) := by
  rw [← mul_geom_sum]
  refine Commute.isNilpotent_mul_right ?_ hM
  exact Commute.sum_right _ _ _ fun i _ =>
    ((Commute.refl M).sub_left (Commute.one_left M)).pow_right i

omit [CharZero F] in
/-- Evaluation along `t ↦ c t`. -/
theorem mapMatrix_aeval_comp (Φ : Matrix κ κ F[X]) (b c : F) :
    (aeval b).mapMatrix ((aeval (C c * X) : F[X] →ₐ[F] F[X]).mapMatrix Φ) =
      (aeval (c * b)).mapMatrix Φ := by
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply]
  rw [← aeval_algHom_apply]
  simp

omit [CharZero F] in
/-- Over a field, a nilpotent square matrix vanishes in the power given by its size. -/
theorem matrix_pow_card_eq_zero {M : Matrix κ κ F} (hM : IsNilpotent M) :
    M ^ Fintype.card κ = 0 := by
  have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hM
  rw [isNilpotent_iff_eq_zero, sub_eq_zero] at h
  simpa [h] using Matrix.aeval_self_charpoly M

/-- A polynomial matrix all of whose integral specializations are unipotent has only
unipotent specializations. -/
theorem isNilpotent_eval_sub_one {Φ : Matrix κ κ F[X]}
    (h : ∀ k : ℕ, IsNilpotent ((aeval (k : F)).mapMatrix Φ - 1)) (c : F) :
    IsNilpotent ((aeval c).mapMatrix Φ - 1) := by
  refine ⟨Fintype.card κ, ?_⟩
  have hz : (Φ - 1) ^ Fintype.card κ = 0 := by
    apply matrix_eq_of_eval_natCast
    intro k
    rw [map_pow, map_sub, map_one, map_zero]
    exact matrix_pow_card_eq_zero (h k)
  have := congrArg (aeval c).mapMatrix hz
  rwa [map_pow, map_sub, map_one, map_zero] at this

/-- The polynomial family of powers of a unipotent matrix. -/
theorem exists_powerFamily {U : Matrix κ κ F} (hU : IsNilpotent (U - 1)) :
    ∃ Ψ : Matrix κ κ F[X], IsUnit Ψ ∧ (∀ k : ℕ, (aeval (k : F)).mapMatrix Ψ = U ^ k) ∧
      (aeval (1 : F)).mapMatrix Ψ = U := by
  obtain ⟨Ψ, hΨ, hk, h1⟩ := exists_polynomial_unipotent_family U hU 1 one_pos
  refine ⟨Ψ, hΨ, fun k => by rw [hk, one_mul], ?_⟩
  simpa using h1

/-- Specializations of a power family are multiplicative along `t ↦ N t`. -/
theorem powerFamily_pow {A : Matrix κ κ F} {Ψ : Matrix κ κ F[X]}
    (hΨ : ∀ k : ℕ, (aeval (k : F)).mapMatrix Ψ = A ^ k) (N : ℕ) (c : F) :
    (aeval c).mapMatrix Ψ ^ N = (aeval ((N : F) * c)).mapMatrix Ψ := by
  have h : Ψ ^ N = (aeval (C (N : F) * X) : F[X] →ₐ[F] F[X]).mapMatrix Ψ := by
    apply matrix_eq_of_eval_natCast
    intro k
    rw [map_pow, hΨ, mapMatrix_aeval_comp, ← Nat.cast_mul, hΨ, ← pow_mul, mul_comm]
  rw [← map_pow, h, mapMatrix_aeval_comp]

/-- A unipotent `N`-th root is the specialization at `1 / N` of the power family of its
`N`-th power. -/
theorem powerFamily_eval_inv {W : Matrix κ κ F} (hW : IsNilpotent (W - 1))
    {N : ℕ} (hN : 0 < N) {Ψ : Matrix κ κ F[X]}
    (hΨ : ∀ k : ℕ, (aeval (k : F)).mapMatrix Ψ = (W ^ N) ^ k) :
    (aeval ((N : F)⁻¹)).mapMatrix Ψ = W := by
  obtain ⟨Φ, -, hΦk, hΦ1⟩ := exists_powerFamily hW
  have h : (aeval (C (N : F) * X) : F[X] →ₐ[F] F[X]).mapMatrix Φ = Ψ := by
    apply matrix_eq_of_eval_natCast
    intro k
    rw [mapMatrix_aeval_comp, ← Nat.cast_mul, hΦk, hΨ, pow_mul]
  have hN' : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [← h, mapMatrix_aeval_comp, mul_inv_cancel₀ hN', hΦ1]

end Matrix

variable {F : Type w} [Field F] [CharZero F]

/-- **Unipotent roots.** Over a field of characteristic zero, a unipotent rational point of an
affine group of finite type has a unique unipotent `N`-th root for every `N > 0`. -/
theorem existsUnique_unipotent_root {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {x : rationalPoints G}
    (hx : IsUnipotentSection x) {N : ℕ} (hN : 0 < N) :
    ∃! v : rationalPoints G, IsUnipotentSection v ∧ v ^ N = x := by
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement.{w} F G inferInstance inferInstance
  have : Mono ρ.hom.hom := hρ.mono_overHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hinj := ρ.rationalMatrix_injective
  obtain ⟨Ψ, hΨu, hΨk, -⟩ := exists_powerFamily (hx n ρ)
  obtain ⟨y, hy⟩ := exists_affinePoint_of_specializations ρ hρ F[X]
    (fun k : ℕ => (aeval (k : F) : F[X] →ₐ[F] F))
    (fun b hb => UnipotentMatrix.polynomial_eq_zero_of_eval_natCast F b fun k => by
      simpa using hb k) hΨu.unit fun k => ⟨x ^ k, by
        rw [IsUnit.unit_spec, hΨk, map_pow, Units.val_pow_eq_pow_val]⟩
  have hspec : ∀ k : ℕ, specialize (aeval (k : F)) y = x ^ k := by
    intro k
    apply hinj
    apply Units.ext
    rw [rationalMatrix_specialize, hy, IsUnit.unit_spec, hΨk, map_pow, Units.val_pow_eq_pow_val]
  have hv : (ρ.rationalMatrix (specialize (aeval ((N : F)⁻¹)) y) : Matrix (Fin n) (Fin n) F) =
      (aeval ((N : F)⁻¹)).mapMatrix Ψ := by
    rw [rationalMatrix_specialize, hy, IsUnit.unit_spec]
  have hN' : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨specialize (aeval ((N : F)⁻¹)) y, ⟨?_, ?_⟩, ?_⟩
  · intro r ρ'
    let Φ : Matrix (Fin r) (Fin r) F[X] := ρ'.affineMatrix (CommAlgCat.of F F[X]) y
    have hΦ (c : F) : (ρ'.rationalMatrix (specialize (aeval c) y) : Matrix (Fin r) (Fin r) F) =
        (aeval c).mapMatrix Φ := rationalMatrix_specialize ρ' (aeval c) y
    rw [hΦ]
    refine isNilpotent_eval_sub_one (fun k => ?_) _
    rw [← hΦ, hspec, map_pow, Units.val_pow_eq_pow_val]
    exact isNilpotent_pow_sub_one (hx r ρ') k
  · apply hinj
    apply Units.ext
    rw [map_pow, Units.val_pow_eq_pow_val, hv, powerFamily_pow hΨk, mul_inv_cancel₀ hN',
      ← Nat.cast_one, hΨk, pow_one]
  · rintro v' ⟨hv'u, hv'N⟩
    apply hinj
    apply Units.ext
    rw [hv]
    refine (powerFamily_eval_inv (hv'u n ρ) hN fun k => ?_).symm
    rw [hΨk, ← hv'N, map_pow, Units.val_pow_eq_pow_val]

end Langlands.TraceFormula.GeometricKernel
