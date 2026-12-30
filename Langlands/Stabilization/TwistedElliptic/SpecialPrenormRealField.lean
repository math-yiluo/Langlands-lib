import Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealization
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Conjugation and a fourth root of minus one over the reals -/

noncomputable section
namespace Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealization

local notation "K" => AlgebraicClosure ℝ

private def complexEquiv : K ≃ₐ[ℝ] ℂ := by
  letI : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  exact IsAlgClosure.equiv ℝ K ℂ

theorem finiteDimensional_closure : FiniteDimensional ℝ K :=
  FiniteDimensional.of_injective complexEquiv.toLinearMap complexEquiv.injective

/-- A complex conjugation on the chosen algebraic closure together with a
norm-one fourth root of minus one. -/
theorem real_data : ∃ (σ : Gal ℝ) (a : K), σ * σ = 1 ∧ σ ≠ 1 ∧
    (∀ τ : Gal ℝ, τ = 1 ∨ τ = σ) ∧ a ^ 4 = -1 ∧ σ a * a = 1 := by
  let e := complexEquiv
  let σ := (e.trans Complex.conjAe).trans e.symm
  have he (x : K) : e (σ x) = Complex.conjAe (e x) := by
    simp only [σ, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (show 0 < 4 by decide)
  refine ⟨σ, a, ?_, ?_, ?_, ha, ?_⟩
  · apply AlgEquiv.ext
    intro x
    apply e.injective
    change e (σ (σ x)) = e x
    rw [he, he]
    exact star_star _
  · intro h
    have hi := he (e.symm Complex.I)
    rw [h, AlgEquiv.one_apply, AlgEquiv.apply_symm_apply] at hi
    have h' := congrArg Complex.im hi
    change (1 : ℝ) = -1 at h'
    linarith
  · intro τ
    let t := (e.symm.trans τ).trans e
    rcases Complex.real_algHom_eq_id_or_conj t.toAlgHom with h | h
    · left
      apply AlgEquiv.ext
      intro x
      apply e.injective
      have hx : e (τ (e.symm (e x))) = e x := congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f (e x)) h
      rwa [AlgEquiv.symm_apply_apply] at hx
    · right
      apply AlgEquiv.ext
      intro x
      apply e.injective
      rw [he]
      have hx : e (τ (e.symm (e x))) = Complex.conjAe (e x) :=
        congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f (e x)) h
      rwa [AlgEquiv.symm_apply_apply] at hx
  · have hn : Complex.normSq (e a) = 1 := by
      apply (pow_left_inj₀ (Complex.normSq_nonneg _) zero_le_one (show (4 : ℕ) ≠ 0 by decide)).mp
      rw [← map_pow, ← map_pow, ha]
      simp
    apply e.injective
    rw [map_mul, he, mul_comm, map_one]
    exact (Complex.mul_conj (e a)).trans (by rw [hn, Complex.ofReal_one])

end Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealization
