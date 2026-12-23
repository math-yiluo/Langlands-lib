import Langlands.TraceFormula.GeometricKernel.FiberBand
import Langlands.TraceFormula.GeometricKernel.JordanProof
import Langlands.TraceFormula.GeometricKernel.ClassStabilityProof
import Langlands.TraceFormula.GeometricKernel.CutoffBoundsProof
import Langlands.Global.ArthurSiegelCoveringProof
import Langlands.Global.ArthurSiegelPartitionProof
import Langlands.Global.ArthurSiegelReductionProof
import Langlands.Global.ArthurParabolicSpacesProof

/-! # The proper correction as a sum of absolutely convergent weighted integrals -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Pointwise

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
open ArthurParabolicSpaces TwistedParabolic.ProjectionProof TwistedParabolic.OrbitCones
open scoped NNReal

local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "R" => roots b.perm
local notation "Λ₀" => fun J => parabolicNormOneSubgroup D.i D.ν (R J)
local notation "μ₀" => fun J => parabolicNormOneQuotientMeasure D.i D.ν (R J) Measure.haar
local notation "f₀" => relativeIntegrand D.reductive D.maximal D.generic D.reflections b
  D.iwasawa D.restriction
local notation "dr" => fiberMeasure D b
local notation "d₀" => fiberDiagonal D b
local notation "v₀" => reducedDiagonal D b

variable (hθ : FixesPair D.i D.ν θ) (hb : b.Transports)

/-- A common positive constant comparing the parabolic quotient measure
with the measures in the reduced integral. -/
def relativeFactor (J : Index b.perm) : ℝ≥0 :=
  (D.relativeIntegral_of_integrable_fiber b hb J).choose

theorem relativeFactor_pos (J : Index b.perm) : 0 < D.relativeFactor b hb J :=
  (D.relativeIntegral_of_integrable_fiber b hb J).choose_spec.1

/-- The proper terms after integration of the fixed split coordinates. -/
def weightedCorrection (ω : A →* Circle) (s : Set A) (f : A → ℂ) (z : A) (t : V D.torus) : ℂ :=
  let := indices D.reductive D.maximal b.perm
  ∑ J ∈ Finset.univ.erase Set.univ, (D.relativeFactor b hb J : ℂ) *
    ∫ r, v₀ J t ω f s z r ∂(dr J)

include hθ hb in
omit [IsAffine G.X.left] in
theorem coarse_stability {s : Set A} (hs : s = Set.univ ∨ ∃ O : Classes θ, s = O.val) :
    (∀ I : Index b.perm, ∀ p ∈ parabolic D.i D.ν (R I), ∀ r : lattice D.i D.ν (R I),
        p * adelicPointsIso F θ r.val.val ∈ s ↔ p ∈ s) ∧
    (∀ a ∈ Γ, ∀ p ∈ Γ, a⁻¹ * p * adelicPointsIso F θ a ∈ s ↔ p ∈ s) := by
  rcases hs with rfl | ⟨O,rfl⟩
  · simp
  exact ⟨fun I => classStability jordan F G D.reductive D.torus D.i D.maximal D.ν D.generic
    θ hθ b hb I O, ((jordan F G D.reductive θ).2.2 O).2.2⟩

include hθ hb in
set_option maxHeartbeats 1000000 in
/-- Uniform deep-chamber convergence for the full set and all coarse classes.
The threshold is independent of the test, the class and the translation. -/
theorem weightedRelative :
    ∃ c : ℝ, ∀ t, D.chamber.Deep c t → ∀ (ω : A →* Circle) (s : Set A),
      Continuous ω → (∀ a ∈ Γ, ω a = 1) → (∀ a ∈ canonicalSubgroup F G, ω a = 1) →
      (s = Set.univ ∨ ∃ O : Classes θ, s = O.val) → ∀ (f : tests F G) (J : Index b.perm),
      Integrable (d₀ J t ω f.val s 0) (dr J) ∧ ∀ z : A,
      Integrable (fun q : LeftCosetSpace (Λ₀ J) => f₀ J t ω f.val s z q.out.val) (μ₀ J) ∧
      Integrable (v₀ J t ω f.val s z) (dr J) ∧
      D.relativeIntegral b ω s f.val z J t = (D.relativeFactor b hb J : ℂ) *
        ∫ r, v₀ J t ω f.val s z r ∂(dr J) := by
  obtain ⟨C,T₁,hCK,hcov⟩ := iwasawaSiegelCovering F G D.torus D.i D.ν D.reductive
    D.maximal D.generic D.K D.iwasawa D.restriction
  have hrel := (iwasawaSiegelPartitionStatement_of_reduction parabolicSpacesComparison
    iwasawaSiegelReduction F G D.torus D.i D.ν D.reductive D.maximal D.generic D.reflections
    D.K D.iwasawa D.restriction).2
  obtain ⟨c,hc⟩ := integrable_bandOnQuotient D.reductive D.maximal D.generic D.reflections b
    D.iwasawa D.restriction C T₁ hθ hb hCK hcov hrel
  refine ⟨c,fun t ht ω s hω hωΓ hωZ hs f J => ?_⟩
  obtain ⟨hr,htw⟩ := D.coarse_stability b hθ hb hs
  have hband := hc t (fun a ha => ht ⟨a,ha⟩) ω f.val s f.property hω hωΓ hωZ hr htw
  have hi := D.integrable_fiberDiagonal_of_bands b hb hω hωΓ hωZ f.property.1.1 f.property.2.1
    hr htw J t (fun n => hband n (Nat.cast_nonneg n) J)
  exact ⟨hi, (D.relativeIntegral_of_integrable_fiber b hb J).choose_spec.2 ω f.val s hω
    hωΓ hωZ f.property.1.1 f.property.2.1 hr htw t hi⟩

variable {D b} {ω : AdelicGroupPoints F G →* Circle} {d : ℕ} {s : Set (AdelicGroupPoints F G)}

namespace HasExpansion

variable (h : D.HasExpansion b ω d)
  (hω : Continuous ω) (hωΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  (hωZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
  (hs : s = Set.univ ∨ ∃ O : Classes θ, s = O.val)

include h hθ hb hω hωΓ hωZ in
set_option maxHeartbeats 1000000 in
/-- The actual integrated conjugation formula, uniformly for tests supported
in a given compact set, compact sets of translations and all coarse classes. -/
theorem integrated_conjugation_weighted {Ω U : Set A} (hΩ : IsCompact Ω) (hU : IsCompact U) :
    ∃ c : ℝ, ∀ f : tests F G, Function.support f.val ⊆ Ω → ∀ z ∈ U,
    ∀ s : Set A, s = Set.univ ∨ (∃ O : Classes θ, s = O.val) → ∀ t, D.chamber.Deep c t →
      D.integrated b ω s (conjugation D.reductive θ z f).val t = (ω z : ℂ) *
        (D.integrated b ω s f.val t + D.weightedCorrection b hb ω s f.val z t) := by
  obtain ⟨c,hc⟩ := D.weightedRelative b hθ hb
  obtain ⟨a,ha⟩ := h.properSum_integrable cutoffBounds hΩ hU
  obtain ⟨e,he⟩ := h.shifted_integrable hΩ hU
  refine ⟨max c (max a e), fun f hf z hz S hS t ht => ?_⟩
  have hw := hc t (ht.mono (le_max_left _ _)) ω S hω hωΓ hωZ hS f
  have ht' := ht.mono (le_max_right _ _)
  obtain ⟨hdesc,_,hdiff⟩ := ha f hf z hz S hS t (ht'.mono (le_max_left _ _))
  obtain ⟨hr,htw⟩ := D.coarse_stability b hθ hb hS
  have hu : D.properIntegral b ω S f.val z t = D.unfoldedProper b ω S f.val z t := by
    apply properIntegral_eq_unfoldedProper hdesc
    intro J _
    exact integral_intermediateDiagonal D.reductive D.maximal D.generic D.reflections b
      D.iwasawa D.restriction cutoffBounds hb hω hωΓ hωZ f.property.1.1 f.property.2.1 hr htw
      J t z ((hw J).2 z).1
  have heq : D.unfoldedProper b ω S f.val z t = D.weightedCorrection b hb ω S f.val z t := by
    let := indices D.reductive D.maximal b.perm
    unfold unfoldedProper weightedCorrection
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun J _ => ((hw J).2 z).2.2
  rw [(he f hf z hz S hS t (ht'.mono (le_max_right _ _))).2.2,
    ← heq, ← hu, hdiff, add_sub_cancel]

include h hθ hb hω hωΓ hωZ hs in
/-- Polynomial continuation of the sum of weighted integrals. -/
theorem weightedCorrection_continues (f : tests F G) (z : A) :
    D.chamber.Continues d (D.weightedCorrection b hb ω s f.val z)
      ((ω z : ℂ)⁻¹ • D.continued b ω d s (conjugation D.reductive θ z f).val -
        D.continued b ω d s f.val) := by
  obtain ⟨c,hc⟩ := D.weightedRelative b hθ hb
  obtain ⟨hr,htw⟩ := D.coarse_stability b hθ hb hs
  apply (h.unfoldedProper_continues cutoffBounds hb hω hωΓ hωZ hs hr htw f z
    ⟨c,fun t ht J _ => ((hc t ht ω s hω hωΓ hωZ hs f J).2 z).1⟩).congr
  refine ⟨c,fun t ht => ?_⟩
  let := indices D.reductive D.maximal b.perm
  unfold unfoldedProper weightedCorrection
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun J _ => ((hc t ht ω s hω hωΓ hωZ hs f J).2 z).2.2

include h hθ hb hω hωΓ hωZ hs in
/-- Conjugation at an arbitrary parameter through the continued weighted correction. -/
theorem evaluation_conjugation_weighted (f : tests F G) (z : A) (t : V D.torus) :
    h.evaluation hs t (conjugation D.reductive θ z f) = (ω z : ℂ) *
      (h.evaluation hs t f + D.chamber.polynomial d (D.weightedCorrection b hb ω s f.val z) t) := by
  rw [h.evaluation_eq_add_proper hs f z t,
    (h.weightedCorrection_continues hθ hb hω hωΓ hωZ hs f z).polynomial_eq]
  rfl

end HasExpansion
end Langlands.TraceFormula.Ordinary.Truncation.Data
