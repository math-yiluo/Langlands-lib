import Langlands.Stabilization.TwistedElliptic.TraceDensityTransition
import Langlands.Stabilization.TwistedElliptic.InnerTransportLocal

/-! # Composing local comparisons through an intermediate matrix chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

section Charts

variable {B C : Type v} [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
  {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] {k d e : ℕ}
  {S T : Subgroup B} {R : Subgroup C} {M : B → Matrix (Fin k) (Fin k) K}
  {N : C → Matrix (Fin k) (Fin k) K} {p : ℕ}

private theorem dim_of_gram {c : Chart S M d} {b : Chart S M e}
    (hc : c.gram.det ≠ 0) (hb : b.gram.det ≠ 0) : d = e := by
  obtain ⟨L, _⟩ := Chart.exists_transition_same hc hb
  simpa only [Module.finrank_pi, Fintype.card_fin] using L.toLinearEquiv.finrank_eq

/-- Use a single chart on the intermediate subgroup to factor every permitted
local ratio. Its dimension is forced by the nonsingular trace pairings. -/
private theorem through_chart (h : ∃ U V a, LocalRatio S T M M p U V a)
    (h' : ∃ V W b, LocalRatio T R M N p V W b) :
    (∃ U W a, LocalRatio S R M N p U W a) ∧
    ∀ U W c, LocalRatio S R M N p U W c →
      ∃ V a b, LocalRatio S T M M p U V a ∧ LocalRatio T R M N p V W b ∧ a * b = c := by
  obtain ⟨_, _, _, d, x, y, hx, hy, _⟩ := h
  obtain ⟨_, _, _, e, y', z, hy', hz, _⟩ := h'
  obtain rfl := dim_of_gram hy hy'
  refine ⟨⟨_, _, _, _, x, z, hx, hz, rfl, rfl, rfl⟩, ?_⟩
  rintro _ _ _ ⟨m, u, w, hu, hw, rfl, rfl, rfl⟩
  obtain rfl := dim_of_gram hx hu
  exact ⟨y.tube {1}, _, _, ⟨_, u, y, hu, hy, rfl, rfl, rfl⟩,
    ⟨_, y, w, hy, hw, rfl, rfl, rfl⟩, div_mul_div_cancel₀ (y.density_pos p hy).ne'⟩

end Charts

variable {F : Type u} [Field F] [NumberField F]
  {H J : GroupScheme (Spec (CommRingCat.of F))}
  {S T : Subgroup (AdelicGroupPoints F H)} {R : Subgroup (AdelicGroupPoints F J)}
  {p : Place F} {k : ℕ} {ρ : MatrixRepresentation H (Fin k)} {τ : MatrixRepresentation J (Fin k)}

/-- Every nondegenerate chart pair gives the specified ratio for these
one-place measures, and at least one such pair exists. -/
def SliceMatch (p : Place F) (m : Measure (atOnly S p)) (n : Measure (atOnly R p))
    (ρ : MatrixRepresentation H (Fin k)) (τ : MatrixRepresentation J (Fin k)) : Prop :=
  (∃ U V a, RatioAt S R ρ τ U V a p) ∧
    ∀ U V a, RatioAt S R ρ τ U V a p →
      Tendsto (fun r => (m (Subtype.val ⁻¹' U r)).toReal / (n (Subtype.val ⁻¹' V r)).toReal)
        (𝓝[>] (0 : ℝ)) (𝓝 a)

private theorem through_place (h : ∃ U V a, RatioAt S T ρ ρ U V a p)
    (h' : ∃ V W b, RatioAt T R ρ τ V W b p) :
    (∃ U W a, RatioAt S R ρ τ U W a p) ∧
    ∀ U W c, RatioAt S R ρ τ U W c p →
      ∃ V a b, RatioAt S T ρ ρ U V a p ∧ RatioAt T R ρ τ V W b p ∧ a * b = c := by
  cases p with
  | inl w =>
    let : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    exact through_chart (K := w.Completion) h h'
  | inr v =>
    let : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    exact through_chart (K := FiniteCompletion F v) h h'

namespace SliceMatch

variable {m : Measure (atOnly S p)} {n : Measure (atOnly T p)} {l : Measure (atOnly R p)}

theorem trans (h : SliceMatch p m n ρ ρ) (h' : SliceMatch p n l ρ τ) :
    SliceMatch p m l ρ τ := by
  obtain ⟨hex, factor⟩ := through_place h.1 h'.1
  refine ⟨hex, fun U W c hc => ?_⟩
  obtain ⟨V, a, b, ha, hb, rfl⟩ := factor U W c hc
  have hu := h.2 U V a ha
  refine (hu.mul (h'.2 V W b hb)).congr' ?_
  filter_upwards [hu.eventually_ne ha.pos.ne'] with r hr
  exact div_mul_div_cancel₀ (div_ne_zero_iff.mp hr).2

theorem smul (h : SliceMatch p m l ρ τ) {c : ℝ≥0} (hc : 0 < c) :
    SliceMatch p (c • m) (c • l) ρ τ := by
  refine ⟨h.1, fun U V a ha => (h.2 U V a ha).congr fun r => ?_⟩
  have hc' : (c : ℝ) ≠ 0 := (show (0 : ℝ) < c from hc).ne'
  simp only [Measure.smul_apply, ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul,
    mul_div_mul_left _ _ hc']

end SliceMatch
end Langlands.Stabilization.TwistedElliptic.TraceDensity
