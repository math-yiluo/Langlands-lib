import Langlands.Topology.SemialgebraicTriangulation.Cylindrical.Certificate

/-! # Continuity of the complex roots of the specializations -/

noncomputable section

set_option autoImplicit false

open Filter Topology

namespace Langlands.Topology.SemialgebraicTriangulation.Cylindrical

open Polynomial ComplexConjugate

lemma pow_card_le_norm_prod (s : Multiset ℂ) (α : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ β ∈ s, r ≤ ‖β - α‖) :
    r ^ Multiset.card s ≤ ‖(s.map fun β => α - β).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons, norm_mul]
    have hb := h b (Multiset.mem_cons_self b s)
    have ih' := ih fun β hβ => h β (Multiset.mem_cons_of_mem hβ)
    rw [norm_sub_rev] at hb
    rw [mul_comm ‖α - b‖]
    exact mul_le_mul ih' hb hr (norm_nonneg _)

/-- If every complex root of `f` is at distance at least `r` from `α`, then
`‖f(α)‖ ≥ ‖lc f‖ * r ^ deg f`. -/
lemma norm_lc_mul_pow_le_norm_eval (f : ℂ[X]) (α : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ β ∈ f.roots, r ≤ ‖β - α‖) :
    ‖f.leadingCoeff‖ * r ^ f.natDegree ≤ ‖f.eval α‖ := by
  have hf := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := f))
  have he : f.eval α = f.leadingCoeff * (f.roots.map fun β => α - β).prod := by
    conv_lhs => rw [← hf]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    rw [show (eval α ∘ fun a => X - C a) = fun β => α - β from funext fun β => by simp]
  rw [he, norm_mul, ← IsAlgClosed.card_roots_eq_natDegree (p := f)]
  exact mul_le_mul_of_nonneg_left (pow_card_le_norm_prod _ _ hr h) (norm_nonneg _)

variable {n : ℕ}

/-- The complexified specialization of `P` at `x`. -/
abbrev specC (x : Fin n → ℝ) (P : (MvPolynomial (Fin n) ℝ)[X]) : ℂ[X] :=
  (spec x P).map Complex.ofRealHom

lemma LcConst.natDegree_specC {P : (MvPolynomial (Fin n) ℝ)[X]} (hP : LcConst P)
    (x : Fin n → ℝ) : (specC x P).natDegree = P.natDegree := by
  rw [specC, natDegree_map_eq_of_injective Complex.ofRealHom.injective, hP.natDegree_spec]

lemma LcConst.specC_ne_zero {P : (MvPolynomial (Fin n) ℝ)[X]} (hP : LcConst P)
    (x : Fin n → ℝ) : specC x P ≠ 0 :=
  (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr (hP.spec_ne_zero x)

/-- Root attraction: a root `α` of the complexified specialization at `x0` attracts roots of
the specializations at nearby points. -/
lemma eventually_exists_root_near {P : (MvPolynomial (Fin n) ℝ)[X]} (hP : LcConst P)
    (x0 : Fin n → ℝ) {α : ℂ} (hα : (specC x0 P).eval α = 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in 𝓝 x0, ∃ β ∈ (specC x P).roots, ‖β - α‖ < r := by
  obtain ⟨c, hc, hPc⟩ := hP
  have hpos : 0 < ‖(c : ℂ)‖ * r ^ P.natDegree :=
    mul_pos (by simpa using hc) (pow_pos hr _)
  have hcont := (continuous_evalC_spec P α).tendsto x0
  rw [hα] at hcont
  filter_upwards [hcont (Metric.ball_mem_nhds 0 hpos)] with x hx
  by_contra hne
  push Not at hne
  have hlc : (specC x P).leadingCoeff = (c : ℂ) := by
    rw [specC, leadingCoeff_map_of_injective Complex.ofRealHom.injective,
      leadingCoeff_spec hPc hc]
    rfl
  have hdeg : (specC x P).natDegree = P.natDegree := LcConst.natDegree_specC ⟨c, hc, hPc⟩ x
  have h1 := norm_lc_mul_pow_le_norm_eval (specC x P) α hr.le hne
  rw [hlc, hdeg] at h1
  rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hx
  linarith

/-- Counting argument: if the roots of `R0` are `2r`-separated, `R` has as many points as `R0`
and every point of `R0` has a point of `R` within `r`, then every point of `R` is within `r` of a
point of `R0`, and each disc of radius `r` about a point of `R0` contains only one point of
`R`. -/
lemma matching_of_card {R0 R : Finset ℂ} {r : ℝ}
    (hsep : ∀ α ∈ R0, ∀ α' ∈ R0, α ≠ α' → 2 * r ≤ ‖α - α'‖) (hcard : R.card = R0.card)
    (ha : ∀ α ∈ R0, ∃ β ∈ R, ‖β - α‖ < r) :
    (∀ β ∈ R, ∃ α ∈ R0, ‖β - α‖ < r) ∧
      (∀ α ∈ R0, ∀ β ∈ R, ∀ β' ∈ R, ‖β - α‖ < r → ‖β' - α‖ < r → β = β') := by
  choose φ hφR hφ using ha
  have close : ∀ α ∈ R0, ∀ α' ∈ R0, ∀ β : ℂ, ‖β - α‖ < r → ‖β - α'‖ < r → α = α' := by
    intro α hα α' hα' β h1 h2
    by_contra hne
    have := hsep α hα α' hα' hne
    have h3 : ‖α - α'‖ ≤ ‖β - α‖ + ‖β - α'‖ := by
      calc ‖α - α'‖ = ‖(β - α') - (β - α)‖ := by ring_nf
        _ ≤ ‖β - α'‖ + ‖β - α‖ := norm_sub_le _ _
        _ = ‖β - α‖ + ‖β - α'‖ := add_comm _ _
    linarith
  have hsurj := Finset.surj_on_of_inj_on_of_card_le φ hφR
    (fun a₁ a₂ ha₁ ha₂ he => close a₁ ha₁ a₂ ha₂ (φ a₁ ha₁) (hφ a₁ ha₁) (he ▸ hφ a₂ ha₂))
    hcard.le
  refine ⟨fun β hβ => ?_, fun α hα β hβ β' hβ' h1 h2 => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hsurj β hβ
    exact ⟨a, ha, hφ a ha⟩
  · obtain ⟨a, ha, rfl⟩ := hsurj β hβ
    obtain ⟨a', ha', rfl⟩ := hsurj β' hβ'
    have e1 := close a ha α hα _ (hφ a ha) h1
    have e2 := close a' ha' α hα _ (hφ a' ha') h2
    subst e1
    subst e2
    rfl

lemma specC_eval_ofReal (x : Fin n → ℝ) (P : (MvPolynomial (Fin n) ℝ)[X]) (t : ℝ) :
    (specC x P).eval (t : ℂ) = Complex.ofReal ((spec x P).eval t) := by
  rw [specC, eval_map]
  exact eval₂_at_apply Complex.ofRealHom t

lemma specC_eval_conj (x : Fin n → ℝ) (P : (MvPolynomial (Fin n) ℝ)[X]) (β : ℂ) :
    (specC x P).eval (conj β) = conj ((specC x P).eval β) := by
  rw [specC, eval_map, eval_map, hom_eval₂]
  congr 1
  ext t
  simp

end Langlands.Topology.SemialgebraicTriangulation.Cylindrical
