import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoSphericalSchwartz
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # Rigidity of rank-one exponential polynomials in the upper chamber -/

noncomputable section
set_option autoImplicit false
open Filter Polynomial Langlands.Archimedean Matrix MeasureTheory
open scoped Topology Classical

namespace Langlands.TraceFormula.Ordinary.LocalTrace

variable {Λ : AddSubgroup ℝ}

/-- Evaluate the characters at `x` and the coefficient functions at `t` independently. -/
def ExpPolynomial.freezeCharacters (E : ExpPolynomial Λ) (x : Λ) (t : ℝ) : ℂ :=
  ∑ χ ∈ E.coeff.support, E.coeff χ t * χ x

theorem ExpPolynomial.coeff_injective : Function.Injective (ExpPolynomial.coeff (Λ := Λ)) := by
  rintro ⟨a, ha, pa⟩ ⟨b, hb, pb⟩ h
  exact ExpPolynomial.mk.injEq .. |>.mpr h

namespace SLTwo

private theorem polynomial_on_line {W : Type*} [AddCommGroup W] [Module ℝ W]
    {f : W → ℂ} (hf : f ∈ realCoordinatePolynomials W)
    (x y : W) : ∃ p : ℂ[X], ∀ t : ℝ, f (x + t • y) = p.eval (t : ℂ) := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨l, rfl⟩ := hf
    exact ⟨C (l x : ℂ) + X * C (l y : ℂ), by
      intro t; simp [smul_eq_mul]; exact mul_comm ..⟩
  | algebraMap a => exact ⟨C a, fun t => (eval_C ..).symm⟩
  | add f g _ _ ihf ihg =>
    obtain ⟨p, hp⟩ := ihf
    obtain ⟨q, hq⟩ := ihg
    exact ⟨p + q, by simp [hp, hq]⟩
  | mul f g _ _ ihf ihg =>
    obtain ⟨p, hp⟩ := ihf
    obtain ⟨q, hq⟩ := ihg
    exact ⟨p * q, by simp [hp, hq]⟩

private theorem zero_of_eval_tendsto_zero (p : ℂ[X])
    (h : Tendsto (fun n : ℕ => p.eval (n : ℂ)) atTop (𝓝 0)) : p = 0 := by
  rcases le_or_gt p.degree 0 with hd | hd
  · rw [eq_C_of_degree_le_zero hd] at h ⊢
    let c := p.coeff 0
    have h0 : c = 0 := tendsto_nhds_unique tendsto_const_nhds (by simpa using h :
      Tendsto (fun _ : ℕ => c) atTop (𝓝 0))
    rw [show p.coeff 0 = 0 from h0, map_zero]
  · have ht := p.tendsto_norm_atTop hd (z := fun n : ℕ => (n : ℂ)) (l := atTop)
      (by simpa using (tendsto_natCast_atTop_atTop (R := ℝ)))
    exact False.elim (not_tendsto_atTop_of_tendsto_nhds h.norm ht)

private theorem common_period (E : ExpPolynomial Λ) :
    ∃ N : ℕ, 0 < N ∧ ∀ χ ∈ E.coeff.support, ∀ y : Λ, χ (N • y) = 1 := by
  choose! d hd hd' using E.finiteOrder
  refine ⟨∏ χ ∈ E.coeff.support, d χ, Finset.prod_pos hd, fun χ hχ y => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem d hχ
  rw [hk, mul_smul, hd' χ hχ]

private theorem line_vanishes (E : ExpPolynomial Λ) (x y : Λ)
    (hy : ∀ χ ∈ E.coeff.support, χ y = 1)
    (ht : Tendsto (fun n : ℕ => E.eval (x + n • y)) atTop (𝓝 0)) (t : ℝ) :
    E.freezeCharacters x ((x : ℝ) + t • (y : ℝ)) = 0 := by
  unfold ExpPolynomial.freezeCharacters
  choose p hp using fun χ => polynomial_on_line (E.polynomial χ) x y
  let q := ∑ χ ∈ E.coeff.support, p χ * C (χ x)
  have he (r : ℝ) : (∑ χ ∈ E.coeff.support, E.coeff χ ((x : ℝ) + r • (y : ℝ)) * χ x) =
      q.eval (r : ℂ) := by simp only [q, eval_finsetSum, hp, eval_mul, eval_C]
  suffices q = 0 by rw [he, this, eval_zero]
  apply zero_of_eval_tendsto_zero
  apply ht.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [← Complex.ofReal_natCast, ← he]
  unfold ExpPolynomial.eval Finsupp.sum
  refine Finset.sum_congr rfl fun χ hχ => ?_
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, Nat.cast_smul_eq_nsmul,
    AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, hy χ hχ, one_pow, mul_one]

/-- A translate of any positive ray goes to infinity in the closed upper chamber. -/
theorem tendsto_upperRay (x y : Λ) (hy : 0 < (y : ℝ)) :
    Tendsto (fun n : ℕ => x + n • y) atTop (regionFilter Λ root 1) := by
  have ht : Tendsto (fun n : ℕ => ((x + n • y : Λ) : ℝ)) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ((b - x) / y))] with n hn
    rw [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, nsmul_eq_mul]
    exact sub_le_iff_le_add'.mp ((div_le_iff₀ hy).mp hn)
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
  · apply ht.congr'
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with n hn
    exact (Real.norm_of_nonneg hn).symm
  · filter_upwards [ht.eventually (eventually_ge_atTop 0)] with n hn
    intro i
    simp only [root, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, one_mul,
      Real.norm_of_nonneg hn]
    linarith

/-- Vanishing at infinity kills each polynomial obtained by fixing character values. -/
theorem freezeCharacters_eq_zero (y : Λ) (hy : 0 < (y : ℝ)) (E : ExpPolynomial Λ)
    (he : Tendsto E.eval (regionFilter Λ root 1) (𝓝 0)) (x : Λ) (t : ℝ) :
    E.freezeCharacters x t = 0 := by
  obtain ⟨N, hN, hper⟩ := common_period E
  have hp : 0 < ((N • y : Λ) : ℝ) := by
    rw [AddSubgroup.coe_nsmul, nsmul_eq_mul]
    exact mul_pos (Nat.cast_pos.mpr hN) hy
  have h := line_vanishes E x (N • y) (fun χ hχ => hper χ hχ y)
    (he.comp (tendsto_upperRay x _ hp)) ((t - x) / ((N • y : Λ) : ℝ))
  rwa [smul_eq_mul, div_mul_cancel₀ _ hp.ne', add_sub_cancel] at h

/-- In rank one every coefficient, as a function on the entire real line, is determined
by the asymptotic class modulo functions tending to zero. -/
theorem expPolynomial_eq_zero (y : Λ) (hy : 0 < (y : ℝ)) (E : ExpPolynomial Λ)
    (he : Tendsto E.eval (regionFilter Λ root 1) (𝓝 0)) : E = 0 := by
  apply ExpPolynomial.coeff_injective
  ext χ t
  have li := (linearIndependent_monoidHom (Multiplicative Λ) ℂ).comp
    AddChar.toMonoidHomEquiv AddChar.toMonoidHomEquiv.injective
  have hsum : ∑ ψ ∈ E.coeff.support, E.coeff ψ t •
      (⇑(AddChar.toMonoidHomEquiv ψ) : Multiplicative Λ → ℂ) = 0 := by
    ext x
    simpa only [ExpPolynomial.freezeCharacters, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      AddChar.toMonoidHomEquiv_apply, Pi.zero_apply] using freezeCharacters_eq_zero y hy E he x.toAdd t
  by_cases hm : χ ∈ E.coeff.support
  · exact linearIndependent_iff'.mp li E.coeff.support (fun ψ => E.coeff ψ t) hsum χ hm
  · rw [Finsupp.notMem_support_iff.mp hm]; rfl

theorem expPolynomial_unique (y : Λ) (hy : 0 < (y : ℝ)) {K : Λ → ℂ} {E E' : ExpPolynomial Λ}
    (hE : Tendsto (fun T => K T - E.eval T) (regionFilter Λ root 1) (𝓝 0))
    (hE' : Tendsto (fun T => K T - E'.eval T) (regionFilter Λ root 1) (𝓝 0)) : E = E' := by
  have h0 : E + (-1 : ℂ) • E' = 0 := by
    apply expPolynomial_eq_zero y hy
    have hsub := hE'.sub hE
    rw [sub_zero] at hsub
    refine hsub.congr fun T => ?_
    rw [ExpPolynomial.eval_add, ExpPolynomial.eval_smul]
    ring
  have hc := congrArg ExpPolynomial.coeff h0
  simp only [ExpPolynomial.coeff_add, ExpPolynomial.coeff_smul, ExpPolynomial.coeff_zero,
    neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hc
  exact ExpPolynomial.coeff_injective hc

theorem exists_pos_lattice (F : Type*) [NontriviallyNormedField F] :
    ∃ y : lattice F, 0 < (y : ℝ) := by
  obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm F
  have hn : a ≠ 0 := norm_pos_iff.mp (by linarith)
  exact ⟨⟨Real.log ‖a‖, (mem_lattice_iff F _).mpr ⟨Units.mk0 a hn, rfl⟩⟩, Real.log_pos ha⟩

theorem uniqueConstantTerm (F : Type*) [NontriviallyNormedField F] :
    UniqueConstantTerm (lattice F) (regionFilter (lattice F) root 1) := by
  obtain ⟨y, hy⟩ := exists_pos_lattice F
  intro E hE
  rw [expPolynomial_eq_zero y hy E hE, ExpPolynomial.constantTerm_zero]

namespace Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
  (π : Uniformizer F) {ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle}
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure] (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F)) (hw : IsWeilQuotient F dg dt dq)

/-- On the spherical Schwartz space, the signed volume distribution is the selected
constant with the half-mass correction throughout the nonempty regular range. -/
theorem sphericalDistribution_eq_correctedConstant
    (h : π.SphericalProduct ζ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2) :
    let f := π.sphericalProductEquiv h
    π.sphericalDistribution dg dt ht dq hw h =
      constantTerm (lattice F) (regionFilter (lattice F) root δ)
        (fun T => π.productTruncatedKernel dg f T) -
        (1 / 2 : ℂ) * ∫ z, π.productSplit f z ∂dt.prod (dq.prod dq) :=
  π.sphericalDistribution_correctedConstant dg dt ht dq hw (uniqueConstantTerm F) h hδ hδ'

end Uniformizer
end SLTwo
end Langlands.TraceFormula.Ordinary.LocalTrace
