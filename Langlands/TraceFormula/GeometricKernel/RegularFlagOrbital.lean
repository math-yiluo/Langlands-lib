import Langlands.TraceFormula.GeometricKernel.FlagDensity

/-! # Regular classes as weighted orbital integrals and their continuation -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ENNReal

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  ArthurParabolicSpaces AdelicSiegelFactors RepresentationGrowth Endoscopy.SimultaneousTransfer

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "N₁" => normOneSubgroup F G
local notation "d₀" => Nat.card (Orbit b.perm)
local notation "density" => centralizerFlagDensity D.reductive D.maximal D.reflections b
  D.iwasawa D.restriction
local notation "weight" => centralizerFlagWeight D.reductive D.maximal D.reflections b
  D.iwasawa D.restriction
local notation "orb" => flagOrbitalFunction D.reductive D.maximal D.reflections b
  D.iwasawa D.restriction

/-- The orbital integral over the quotient by the full norm-one twisted
centralizer, with the character averaged against the signed flag weight. -/
def regularFlagOrbital (ω : A →* Circle) (s : Regular θ) (M : OrbitalMeasures θ (regularPoint s))
    (f : A → ℂ) (p : V D.torus) : ℂ :=
  flagOrbitalTerm D.reductive D.maximal D.reflections b D.iwasawa D.restriction p
    (regularPoint s) ω f M

variable (hθ : FixesPair D.i D.ν θ) (hb : b.Transports)

include hθ hb in
set_option maxHeartbeats 1400000 in
/-- Uniform depth for absolute convergence of the centralizer integrals,
with local bounds independent of the character. -/
theorem centralizerFlagWeight_bound :
    ∃ c : ℝ, ∀ p : V D.torus, D.chamber.Deep c p →
    ∀ (d : Γ) (M : OrbitalMeasures θ d) (S : Set (N₁)), IsCompact S →
    ∃ B : ℝ, ∀ ω : A →* Circle, Continuous ω → (∀ a ∈ Γ, ω a = 1) →
      ∀ x ∈ S, let g := density p d ω x
               HasCompactSupport g ∧ Integrable g M.rational ∧
               (∫ q, ‖g q‖ ∂M.rational) ≤ B ∧ ‖weight p d ω M x‖ ≤ B := by
  obtain ⟨C₀,T₀,hCK,hcov⟩ := iwasawaSiegelCovering F G D.torus D.i D.ν D.reductive
    D.maximal D.generic D.K D.iwasawa D.restriction
  have hrel := (iwasawaSiegelPartitionStatement_of_reduction parabolicSpacesComparison
    iwasawaSiegelReduction F G D.torus D.i D.ν D.reductive D.maximal D.generic D.reflections
    D.K D.iwasawa D.restriction).2
  obtain ⟨c,hred⟩ := exists_flagReduction D.reductive D.maximal D.generic D.reflections b
    D.iwasawa D.restriction C₀ hCK T₀ hθ hb hcov hrel
  refine ⟨c,?_⟩
  intro p hp d M S hS
  have h : Continuous (fun x : N₁ => x.val⁻¹ * d.val * adelicPointsIso F θ x.val) :=
    (continuous_subtype_val.inv.mul_const d.val).mul ((adelicPointsIso F θ).continuous.comp
      continuous_subtype_val)
  obtain ⟨E⟩ := hred p (fun a ha => hp ⟨a,ha⟩) _ (hS.image h)
  exact FlagReduction.centralizer_integrable D.generic d hS E hb M

include hθ hb in
set_option maxHeartbeats 1600000 in
/-- One chamber works for the inner integrals at every representative,
the outer integral and the equality with the integrated geometric kernel. -/
theorem integrated_regularFlagOrbital :
    ∃ c : ℝ, ∀ p : V D.torus, D.chamber.Deep c p →
    ∀ ω : A →* Circle, Continuous ω → (∀ a ∈ Γ, ω a = 1) → (∀ a ∈ canonicalSubgroup F G, ω a = 1) →
    ∀ (s : Regular θ) (M : OrbitalMeasures θ (regularPoint s)) (f : tests F G),
    (∀ x : N₁, Integrable (density p (regularPoint s) ω x) M.rational) ∧
    Integrable (orb p (regularPoint s) ω f.val M) M.orbital ∧
    D.integrated b ω (regularClass s).val f.val p = D.regularFlagOrbital b ω s M f.val p := by
  obtain ⟨c₁,hinner⟩ := D.centralizerFlagWeight_bound b hθ hb
  obtain ⟨c₂,hreg⟩ := D.integrated_regularFlag b hθ hb
  refine ⟨max c₁ c₂,?_⟩
  intro p hp ω hω hΓ hZ s M f
  obtain ⟨-,hint,-,he⟩ := hreg p (hp.mono (le_max_right _ _)) ω hω hΓ hZ s f
  obtain ⟨hi,heq⟩ := flagIntegral_eq_orbital D.reductive D.maximal D.generic D.reflections b
    D.iwasawa D.restriction p (regularPoint s) ω f.val M hb hω hΓ f.property.1.1 f.property.2.1 hint
  refine ⟨?_,hi,he.trans heq⟩
  intro x
  obtain ⟨B,h⟩ := hinner p (hp.mono (le_max_left _ _)) (regularPoint s) M {x} isCompact_singleton
  exact (h ω hω hΓ x rfl).2.1

variable {ω : AdelicGroupPoints F G →* Circle} (hω : Continuous ω)
    (hΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
    (hZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)

include hθ hb hω hΓ hZ in
/-- Polynomial continuation for every compatible measure system. -/
theorem regularFlagOrbital_continues (s : Regular θ) (M : OrbitalMeasures θ (regularPoint s))
    (f : tests F G) :
    D.chamber.Continues d₀ (D.regularFlagOrbital b ω s M f.val)
      (D.integrated b ω (regularClass s).val f.val) := by
  obtain ⟨c,hc⟩ := D.integrated_regularFlagOrbital b hθ hb
  exact ⟨(D.regularFlag_continues b hθ hb hω hΓ hZ s f).1,
    c,fun p hp => (hc p hp ω hω hΓ hZ s M f).2.2.symm⟩

include hθ hb hω hΓ hZ in
theorem regularFlagOrbital_polynomial_independent (s : Regular θ)
    (M M' : OrbitalMeasures θ (regularPoint s)) (f : tests F G) :
    D.chamber.polynomial d₀ (D.regularFlagOrbital b ω s M f.val) =
    D.chamber.polynomial d₀ (D.regularFlagOrbital b ω s M' f.val) :=
  (D.regularFlagOrbital_continues b hθ hb hω hΓ hZ s M f).polynomial_eq.trans
    (D.regularFlagOrbital_continues b hθ hb hω hΓ hZ s M' f).polynomial_eq.symm

include hθ hb in
/-- Evaluation at any parameter by finite differences of orbital integrals.
The step works simultaneously for all regular classes, tests, characters
and choices of compatible measures, even if the measures vary by sample. -/
theorem regularFlagOrbital_samples (t : V D.torus) :
    ∃ h : V D.torus, ∀ ω : A →* Circle, Continuous ω → (∀ a ∈ Γ, ω a = 1) →
    (∀ a ∈ canonicalSubgroup F G, ω a = 1) → ∀ (s : Regular θ)
    (M : ℕ → OrbitalMeasures θ (regularPoint s)) (f : tests F G),
    TraceFormula.Truncation.extrapolate d₀
      (fun k => D.regularFlagOrbital b ω s (M k) f.val (t + (k+1) • h)) =
      D.integrated b ω (regularClass s).val f.val t := by
  obtain ⟨c,hc⟩ := D.integrated_regularFlagOrbital b hθ hb
  obtain ⟨h,hh⟩ := D.chamber.exists_step c t
  refine ⟨h,?_⟩
  intro ω hω hΓ hZ s M f
  exact TraceFormula.Truncation.extrapolate_eq (D.regularFlag_continues b hθ hb hω hΓ hZ s f).1
    t h _ fun k _ => (hc _ (hh k) ω hω hΓ hZ s (M k) f).2.2.symm

end Langlands.TraceFormula.Ordinary.Truncation.Data
