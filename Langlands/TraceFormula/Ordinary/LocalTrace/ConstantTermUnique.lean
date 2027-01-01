import Langlands.TraceFormula.Ordinary.LocalTrace.ConstantTermUniqueStatement
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # Uniqueness of the constant term in the truncation chamber -/

noncomputable section
set_option autoImplicit false
open Filter Polynomial Langlands.Archimedean
open scoped Topology Classical

universe u v
namespace Langlands.TraceFormula.Ordinary.LocalTrace

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] {Λ : AddSubgroup W}

private theorem approximate_ray (x : W) (hx : x ∈ Submodule.span ℝ (Λ : Set W)) :
    ∀ a : ℝ, ∃ w : ℕ → Λ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • (w n : W)) atTop (𝓝 (a • x)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    have pos (y : W) (hy : y ∈ Λ) (a : ℝ) (ha : 0 ≤ a) :
        ∃ w : ℕ → Λ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • (w n : W)) atTop (𝓝 (a • y)) := by
      refine ⟨fun n : ℕ => ⌊a * (n : ℝ)⌋₊ • (⟨y, hy⟩ : Λ), ?_⟩
      have h := (tendsto_nat_floor_mul_div_atTop ha).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [Function.comp_def, AddSubgroup.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, div_eq_inv_mul] using h.smul (tendsto_const_nhds (x := y))
    intro a
    rcases le_total 0 a with h | h
    · exact pos x hx a h
    · simpa using pos (-x) (Λ.neg_mem hx) (-a) (neg_nonneg.mpr h)
  | zero => exact fun a => ⟨fun _ => 0, by simp⟩
  | add x y _ _ ihx ihy =>
    intro a
    obtain ⟨v, hv⟩ := ihx a
    obtain ⟨w, hw⟩ := ihy a
    exact ⟨fun n => v n + w n, by simpa [smul_add] using hv.add hw⟩
  | smul r x _ ih =>
    intro a
    rw [smul_smul]
    exact ih _

variable {ι : Type v} {α : ι → W →ₗ[ℝ] ℝ} {δ : ℝ}

private def StrictCone (α : ι → W →ₗ[ℝ] ℝ) (δ : ℝ) : Set W :=
  {x | x ≠ 0 ∧ ∀ i, δ * ‖x‖ < α i x}

private theorem strictCone_smul {x : W} {r : ℝ} (hr : 0 < r) (hx : x ∈ StrictCone α δ) :
    r • x ∈ StrictCone α δ := by
  refine ⟨smul_ne_zero hr.ne' hx.1, fun i => ?_⟩
  rw [norm_smul, Real.norm_of_nonneg hr.le, map_smul, smul_eq_mul, mul_left_comm]
  exact mul_lt_mul_of_pos_left (hx.2 i) hr

variable [Finite ι] [FiniteDimensional ℝ W]

private theorem strictCone_open (α : ι → W →ₗ[ℝ] ℝ) (δ : ℝ) : IsOpen (StrictCone α δ) := by
  have he : StrictCone α δ = ({0} : Set W)ᶜ ∩ ⋂ i, {x : W | δ * ‖x‖ < α i x} := by
    ext x; simp [StrictCone]
  rw [he]
  exact isClosed_singleton.isOpen_compl.inter (isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_const.mul continuous_norm) (α i).continuous_of_finiteDimensional)

private theorem strictCone_lattice (hs : Submodule.span ℝ (Λ : Set W) = ⊤)
    {x : W} (hx : x ∈ StrictCone α δ) : ∃ y : Λ, (y : W) ∈ StrictCone α δ := by
  obtain ⟨w, hw⟩ := approximate_ray (Λ := Λ) x (by rw [hs]; trivial) 1
  rw [one_smul] at hw
  obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop 0).and
    (hw.eventually ((strictCone_open α δ).mem_nhds hx))).exists
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  exact ⟨w n, by simpa only [smul_smul, mul_inv_cancel₀ hp.ne', one_smul] using
    strictCone_smul hp hn'⟩

private theorem ray_tendsto (x y : Λ) (hy : (y : W) ∈ StrictCone α δ) :
    Tendsto (fun n : ℕ => x + n • y) atTop (regionFilter Λ α δ) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • (x : W) + (y : W)) atTop (𝓝 (y : W)) := by
    simpa using ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.smul
      (tendsto_const_nhds (x := (x : W)))).add_const (y : W)
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
  · rw [tendsto_atTop]
    intro b
    have hnorm := norm_pos_iff.mpr hy.1
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ((b + ‖(x : W)‖) / ‖(y : W)‖))] with n hn
    have h := (div_le_iff₀ hnorm).mp hn
    have hl := norm_sub_le ((x : W) + n • (y : W)) (x : W)
    rw [add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast,
      Nat.cast_smul_eq_nsmul] at hl
    simpa only [Function.comp_def, AddSubgroup.coe_add, AddSubgroup.coe_nsmul] using
      (show b ≤ ‖(x : W) + n • (y : W)‖ by linarith)
  · filter_upwards [eventually_gt_atTop 0, ht.eventually
      ((strictCone_open α δ).mem_nhds hy)] with n hn h
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    have h' : ((x + n • y : Λ) : W) ∈ StrictCone α δ := by
      simpa only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, smul_add, smul_smul,
        mul_inv_cancel₀ hp.ne', one_smul, Nat.cast_smul_eq_nsmul] using strictCone_smul hp h
    exact fun i => (h'.2 i).le

section Polynomial

omit [FiniteDimensional ℝ W]

private theorem polynomial_on_line {f : W → ℂ} (hf : f ∈ realCoordinatePolynomials W)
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
    ∑ χ ∈ E.coeff.support, E.coeff χ ((x : W) + t • (y : W)) * χ x = 0 := by
  choose p hp using fun χ => polynomial_on_line (E.polynomial χ) x y
  let q := ∑ χ ∈ E.coeff.support, p χ * C (χ x)
  have he (r : ℝ) : (∑ χ ∈ E.coeff.support, E.coeff χ ((x : W) + r • (y : W)) * χ x) =
      q.eval (r : ℂ) := by simp [q, eval_finsetSum, hp]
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

end Polynomial

/-- Full real span suffices for uniqueness in a chamber containing a strict direction. -/
theorem uniqueConstantTerm_of_span (hs : Submodule.span ℝ (Λ : Set W) = ⊤)
    (h : ∃ x : W, x ≠ 0 ∧ ∀ i, δ * ‖x‖ < α i x) :
    UniqueConstantTerm Λ (regionFilter Λ α δ) := by
  intro E hE
  obtain ⟨x₀, hx₀⟩ := h
  obtain ⟨y, hy⟩ := strictCone_lattice (α := α) (δ := δ) hs hx₀
  obtain ⟨N, hN, hperiod⟩ := common_period E
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hd : ((N • y : Λ) : W) ∈ StrictCone α δ := by
    simpa only [AddSubgroup.coe_nsmul, Nat.cast_smul_eq_nsmul] using strictCone_smul hp hy
  have van (x : Λ) : E.eval x = 0 := by
    have hr := ray_tendsto x (N • y) hd
    simpa only [ExpPolynomial.eval, Finsupp.sum, zero_smul, add_zero] using
      line_vanishes E x (N • y) (fun χ hχ => hperiod χ hχ y) (hE.comp hr) 0
  have rel (x : Λ) : ∑ χ ∈ E.coeff.support, E.coeff χ 0 * χ x = 0 := by
    have ht : Tendsto (fun n : ℕ => E.eval (x + n • N • x)) atTop (𝓝 0) := by
      simp [van]
    have he := line_vanishes E x (N • x) (fun χ hχ => hperiod χ hχ x) ht (-(N : ℝ)⁻¹)
    have h0 : (x : W) + (-(N : ℝ)⁻¹) • ((N • x : Λ) : W) = 0 := by
      rw [AddSubgroup.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, neg_mul,
        inv_mul_cancel₀ hp.ne', neg_one_smul, add_neg_cancel]
    rwa [h0] at he
  have li := (linearIndependent_monoidHom (Multiplicative Λ) ℂ).comp
    AddChar.toMonoidHomEquiv AddChar.toMonoidHomEquiv.injective
  have hsum : ∑ χ ∈ E.coeff.support, E.coeff χ 0 •
      (⇑(AddChar.toMonoidHomEquiv χ) : Multiplicative Λ → ℂ) = 0 := by
    ext x
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, AddChar.toMonoidHomEquiv_apply,
      Pi.zero_apply] using rel x.toAdd
  by_cases hm : (1 : AddChar Λ ℂ) ∈ E.coeff.support
  · exact linearIndependent_iff'.mp li E.coeff.support (fun χ => E.coeff χ 0) hsum 1 hm
  · rw [ExpPolynomial.constantTerm, Finsupp.notMem_support_iff.mp hm]; rfl

/-- Uniqueness of the constant term for the real-space and full-lattice truncation regions. -/
theorem uniqueConstantTerm : UniqueConstantTermStatement.{u, v} := by
  intro W _ _ _ Λ ι _ α δ hΛ h
  refine uniqueConstantTerm_of_span ?_ h
  rcases hΛ with rfl | hΛ
  · simp
  · exact hΛ.2

end Langlands.TraceFormula.Ordinary.LocalTrace
