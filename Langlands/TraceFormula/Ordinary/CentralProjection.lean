import Langlands.Analysis.Local.QuotientMeasure
import Langlands.Analysis.TraceClassKernelDiagonalCore
import Mathlib.Analysis.Complex.Circle

/-! # Central character projection of an absolutely convergent distribution -/

noncomputable section

open MeasureTheory Langlands.QuotientIntegration
open Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary.CentralProjection

variable {Z : Type*} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
    (Γ : Subgroup Z) [MeasurableSpace (LeftQuotient Γ)]
    (ν : Measure (LeftQuotient Γ)) (ζ : Z →* Circle)

/-- Central projection of the function of the translating element. The formula uses
one representative per coset. For an automorphic series the integrand descends. -/
def average (J : Z → ℂ) : ℂ :=
  ∫ q : LeftQuotient Γ, J q.out * (ζ q.out : ℂ) ∂ν

omit [TopologicalSpace Z] [IsTopologicalGroup Z] [MeasurableSpace (LeftQuotient Γ)] in
lemma out_mk (hζ : ∀ γ : Γ, ζ γ = 1) (z : Z) :
    ζ (leftQuotientMap Γ z).out = ζ z := by
  let f := descend Γ ζ (fun γ x => by rw [map_mul, hζ, one_mul])
  change f (Quotient.mk _ (leftQuotientMap Γ z).out) = f (leftQuotientMap Γ z)
  rw [Quotient.out_eq]

omit [MeasurableSpace (LeftQuotient Γ)] in
lemma continuous_out (cζ : Continuous ζ) (hζ : ∀ γ : Γ, ζ γ = 1) :
    Continuous (fun q : LeftQuotient Γ => (ζ q.out : ℂ)) := by
  apply (leftQuotient_isOpenQuotientMap Γ).isQuotientMap.continuous_iff.mpr
  simpa only [Function.comp_def, out_mk Γ ζ hζ] using
    (show Continuous (fun z => (ζ z : ℂ)) from continuous_subtype_val.comp cζ)

variable [BorelSpace (LeftQuotient Γ)] [IsProbabilityMeasure ν]

/-- Orthogonality on the rational quotient, with the inverse on the translating character. -/
theorem orthogonality (hν : ∀ g : Z, MeasurePreserving (rightTranslate Γ g) ν ν)
    (hζ : ∀ γ : Γ, ζ γ = 1) (χ : Z →* Circle) (hχ : ∀ γ : Γ, χ γ = 1)
    [Decidable (χ = ζ)] :
    average Γ ν ζ (fun z => (χ z : ℂ)⁻¹) = if χ = ζ then 1 else 0 := by
  split
  · rename_i he
    subst χ
    simp [average]
  rename_i hne
  obtain ⟨g, hg⟩ : ∃ g, χ g ≠ ζ g := by
    by_contra! he
    exact hne (MonoidHom.ext he)
  let F := fun q : LeftQuotient Γ => (χ q.out : ℂ)⁻¹ * (ζ q.out : ℂ)
  have heq : ∀ q, F (rightTranslate Γ g q) = F q * ((χ g : ℂ)⁻¹ * (ζ g : ℂ)) := by
    intro q
    induction q using Quotient.inductionOn with
    | _ z =>
      change F (leftQuotientMap Γ (z * g)) = F (leftQuotientMap Γ z) * _
      simp only [F, out_mk Γ χ hχ, out_mk Γ ζ hζ, map_mul, Circle.coe_mul, mul_inv_rev]
      ac_rfl
  have hinv : (∫ q, F (rightTranslate Γ g q) ∂ν) = ∫ q, F q ∂ν :=
    (hν g).integral_comp (rightTranslate Γ g).toMeasurableEquiv.measurableEmbedding F
  simp_rw [heq, integral_mul_const] at hinv
  change (∫ q, F q ∂ν) = 0
  by_contra h
  apply hg
  have hratio := mul_left_cancel₀ h (hinv.trans (mul_one _).symm)
  exact Subtype.ext ((inv_mul_eq_one₀ (Circle.coe_ne_zero _)).mp hratio)

variable {ι : Type*} (χ : ι → Z →* Circle) (a : ι → ℂ)

/-- An absolutely summable expansion can be integrated term by term against ζ.
Only the nonzero coefficients need to be counted. -/
theorem average_eq_tsum (hν : ∀ g : Z, MeasurePreserving (rightTranslate Γ g) ν ν)
    (cζ : Continuous ζ) (hζ : ∀ γ : Γ, ζ γ = 1)
    (cχ : ∀ i, Continuous (χ i)) (hχ : ∀ i, ∀ γ : Γ, χ i γ = 1)
    (ha : Summable (fun i => ‖a i‖)) (J : Z → ℂ)
    (hJ : ∀ z, J z = ∑' i, (χ i z : ℂ)⁻¹ * a i) :
    Integrable (fun q : LeftQuotient Γ => J q.out * (ζ q.out : ℂ)) ν ∧
    average Γ ν ζ J = ∑' i : {i // χ i = ζ}, a i := by
  classical
  let F := fun (i : ι) (q : LeftQuotient Γ) =>
    ((χ i q.out : ℂ)⁻¹ * (ζ q.out : ℂ)) * a i
  have hn (i : ι) (q : LeftQuotient Γ) : ‖F i q‖ = ‖a i‖ := by simp [F]
  have hint (i : ι) : Integrable (F i) ν := by
    have hc : Continuous (F i) :=
      (((continuous_out Γ (χ i) (cχ i) (hχ i)).inv₀ (fun _ => Circle.coe_ne_zero _)).mul
        (continuous_out Γ ζ cζ hζ)).mul continuous_const
    exact (integrable_const ‖a i‖).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => (hn i q).le)
  let s := Function.support a
  have : Countable s := (ha.of_norm.countable_support).to_subtype
  have hsum : Summable (fun i : s => ∫ q, ‖F i q‖ ∂ν) := by
    simp only [hn, integral_const, probReal_univ, one_smul]
    exact ha.subtype s
  have hrewrite : (fun q : LeftQuotient Γ => J q.out * (ζ q.out : ℂ)) =
      fun q => ∑' i : s, F i q := by
    funext q
    rw [hJ, ← tsum_mul_right]
    symm
    refine (tsum_subtype_eq_of_support_subset (f := fun i => F i q) (s := s) ?_).trans ?_
    · intro i hi hai
      exact hi (by simp [F, show a i = 0 from hai])
    · exact tsum_congr (fun i => by dsimp [F]; ac_rfl)
  unfold average
  rw [hrewrite]
  refine ⟨KernelDiagonal.integrable_tsum_of_summable_integral_norm (fun i : s => hint i) hsum, ?_⟩
  rw [← integral_tsum_of_summable_integral_norm (fun i : s => hint i) hsum]
  let t := {i | χ i = ζ}
  change _ = ∑' i : t, a i
  rw [tsum_subtype t a]
  refine (tsum_congr (g := fun i : s => t.indicator a i) ?_).trans
    (tsum_subtype_eq_of_support_subset (f := t.indicator a) (s := s) ?_)
  · intro i
    dsimp only [F]
    rw [integral_mul_const]
    change average Γ ν ζ (fun z => (χ i z : ℂ)⁻¹) * a i = _
    rw [orthogonality Γ ν ζ hν hζ (χ i) (hχ i)]
    by_cases h : χ i = ζ <;> simp [t, Set.indicator, h]
  · intro i hi hai
    exact hi (by simp [Set.indicator, show a i = 0 from hai])

end Langlands.TraceFormula.Ordinary.CentralProjection
