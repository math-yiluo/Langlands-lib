import Langlands.TraceFormula.Ordinary.WeylRestriction
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Topology

/-! # Separation of inducing families by analytic characters -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3500000

open MeasureTheory
open scoped Classical RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary

section Lines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuity and real analyticity on every real affine line. -/
def AnalyticOnLines (f : E → ℂ) : Prop :=
  Continuous f ∧ ∀ x y : E, AnalyticOnNhd ℝ (fun r : ℝ => f (x + r • y)) Set.univ

namespace AnalyticOnLines

variable {f g : E → ℂ}

theorem comp_isometry {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hf : AnalyticOnLines f) (e : Y ≃ₗᵢ[ℝ] E) : AnalyticOnLines (f ∘ e) := by
  refine ⟨hf.1.comp e.continuous, fun x y => ?_⟩
  simpa only [Function.comp_apply, map_add, map_smul] using hf.2 (e x) (e y)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- A single point distinguishing two line-analytic functions suffices
for almost everywhere inequality, also in dimension zero. -/
theorem ae_ne (hf : AnalyticOnLines f) (hg : AnalyticOnLines g)
    (μ : Measure E) [μ.IsAddHaarMeasure] {x : E} (hx : f x ≠ g x) :
    ∀ᵐ y ∂μ, f y ≠ g y := by
  have hl (y : E) : ∀ᵐ r : ℝ, f (x + r • y) ≠ g (x + r • y) := by
    have hd := ((hf.2 x y).eqOn_or_eventually_ne_of_preconnected (hg.2 x y)
      isPreconnected_univ).resolve_left (fun he => hx (by simpa using he (Set.mem_univ 0)))
    have hμ := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ))
      MeasurableSet.univ
    rw [Measure.restrict_univ] at hμ
    exact hd.filter_mono hμ
  have hm : MeasurableSet {p : E × ℝ | f (x + p.2 • p.1) ≠ g (x + p.2 • p.1)} := by
    have hc : Continuous (fun p : E × ℝ => x + p.2 • p.1) := by fun_prop
    exact (isClosed_eq (hf.1.comp hc) (hg.1.comp hc)).measurableSet.compl
  have ht : ∀ᵐ r : ℝ, ∀ᵐ y ∂μ, f (x + r • y) ≠ g (x + r • y) :=
    (Measure.ae_ae_comm (p := fun y r => f (x + r • y) ≠ g (x + r • y)) hm).mp (ae_of_all μ hl)
  obtain ⟨r,hr,ht⟩ := ((Measure.ae_ne volume (0 : ℝ)).and ht).exists
  have hq := (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero hr)).comp
    (quasiMeasurePreserving_add_left μ (-x))
  have hp := hq.ae (p := fun y => f (x + r • y) ≠ g (x + r • y)) ht
  simpa only [Function.comp_apply, smul_inv_smul₀ hr, add_neg_cancel_left] using hp

end AnalyticOnLines
end Lines

namespace LeviInputs.Level.OutsideData

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar normed inner finite measurable borel

universe w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} (D : OutsideData C) {M N : S.Levi}
  (Θ : L.Rep N → L.Tests N → ℂ)

/-- Test the full multiset with multiplicity, in the real coordinates
on the relative imaginary axis. -/
def inducedCharacter (h : M ≤ N) (ρ : P.disc M) (f : L.Tests N)
    (x : ↥(D.a M ⊓ (D.a N)ᗮ)) : ℂ :=
  ((P.constituents h ρ ((D.parameter h).symm x)).map fun π => Θ π f).sum

namespace WeylInduction

variable {D Θ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  {h : M ≤ N} {ρ : P.disc M} (W : D.WeylInduction h ρ) (A : D.AffineParameters N V)

/-- Identification by equality of the entire families of tested characters
along an isometry of matching charts. -/
def Identifies (Θ : L.Rep N → L.Tests N → ℂ) : Prop :=
  ∀ K (k : K ≤ N) (σ : P.disc K) i j
    (e : ↥(D.a M ⊓ (D.a N)ᗮ) ≃ₗᵢ[ℝ] ↥(D.a K ⊓ (D.a N)ᗮ)),
    (∀ x, A.chart M h ρ i x = A.chart K k σ j (e x)) →
    (∀ f x, D.inducedCharacter Θ h ρ f x = D.inducedCharacter Θ k σ f (e x)) →
      ∃ w, ∀ ξ, (W.move w).point ξ = ⟨K,k,σ,D.transition h k e ξ⟩

variable {W A}

theorem separation_of_characters (ha : ∀ K (k : K ≤ N) σ f,
    AnalyticOnLines (D.inducedCharacter Θ k σ f)) (hi : W.Identifies A Θ) :
    W.Separation A := by
  intro K k σ i j e he
  by_cases hm : ∀ f x, D.inducedCharacter Θ h ρ f x = D.inducedCharacter Θ k σ f (e x)
  · exact Or.inl (hi K k σ i j e he hm)
  right
  push Not at hm
  obtain ⟨f,x,hx⟩ := hm
  have := D.haar h
  have hd := (ha M h ρ f).ae_ne ((ha K k σ f).comp_isometry e)
    ((P.axis h).map (D.parameter h)) (x := x) hx
  filter_upwards [ae_of_ae_map (D.parameter h).measurable.aemeasurable hd] with ξ hξ
  intro hp
  apply hξ
  simp only [inducedCharacter, MeasurableEquiv.symm_apply_apply, Function.comp_apply, hp]
  rfl

end WeylInduction
end LeviInputs.Level.OutsideData
end Langlands.TraceFormula.Ordinary
