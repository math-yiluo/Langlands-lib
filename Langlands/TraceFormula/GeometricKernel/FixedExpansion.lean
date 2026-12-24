import Langlands.TraceFormula.GeometricKernel.ParameterSum
import Langlands.TraceFormula.GeometricKernel.FixedConvergenceProof
import Langlands.TraceFormula.TwistedParabolic.BasedProof

/-! # Ordinary and twisted expansions for fixed geometric data -/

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

variable (hθ : FixesPair D.i D.ν θ) (hb : b.Transports)

variable {ω : AdelicGroupPoints F G →* Circle} {s : Set (AdelicGroupPoints F G)}
  (hω : Continuous ω) (hωΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  (hωZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
  (hs : s = Set.univ ∨ ∃ O : Classes θ, s = O.val)

local notation "d₀" => Nat.card (Orbit b.perm)

include hθ hb hω hωΓ hωZ in
set_option maxHeartbeats 1200000 in
/-- Expansion for the chosen compact subgroup, torus and reflection data. -/
theorem hasExpansion : D.HasExpansion b ω d₀ := by
  intro Ω hΩ
  obtain ⟨C,T₁,hCK,hcov⟩ := iwasawaSiegelCovering F G D.torus D.i D.ν D.reductive
    D.maximal D.generic D.K D.iwasawa D.restriction
  have hrel := (iwasawaSiegelPartitionStatement_of_reduction parabolicSpacesComparison
    iwasawaSiegelReduction F G D.torus D.i D.ν D.reductive D.maximal D.generic D.reflections
    D.K D.iwasawa D.restriction).2
  obtain ⟨c,S,hS⟩ := fixedConvergence F G D.reductive D.torus D.i D.maximal D.ν D.generic
    D.reflections θ hθ b hb D.K D.iwasawa D.restriction C T₁ hCK hcov hrel Ω hΩ
  refine ⟨c,S,fun f hf hsub => ?_⟩
  have ht (t) (hd : D.chamber.Deep c t) :=
    hS ω hω hωΓ hωZ f hf hsub t (fun a ha => hd ⟨a,ha⟩)
  constructor
  · intro s hs
    obtain ⟨-,hp,hz⟩ := D.integrated_polynomial b hθ hb hω hωΓ hωZ hs ⟨f,hf⟩
    refine ⟨D.integrated b ω s f, hp, hz, fun t hd => ?_⟩
    obtain ⟨-,he,hi,hl⟩ := (ht t hd).1 s hs
    exact ⟨he,hi,rfl,hl⟩
  · intro t hd
    obtain ⟨-,hz,-,-,-,he⟩ := ht t hd
    refine ⟨fun o ho => ?_,he⟩
    exact (congrArg (fun g : CanonicalQuotient F G → ℂ =>
      ∫ q, g q ∂canonicalMeasure F G) (hz o ho)).trans (by simp)

omit [LocallyOfFiniteType G.X.hom] [IsAffine G.X.left] in
theorem identityOrbit_card : Nat.card (Orbit D.identityAction.perm) = D.degree := by
  have h : D.identityAction.perm = 1 := by
    ext a
    simp [identityAction, characterLattice.congr_apply]
  rw [h]
  apply Eq.symm
  apply Nat.card_congr
  exact Equiv.ofBijective (orbit 1)
    ⟨fun _ _ he => Equiv.Perm.sameCycle_one.mp (Quotient.exact he),
      fun o => ⟨o.out, Quotient.out_eq o⟩⟩

/-- The ordinary specialization uses the same compact and degree counted by simple roots. -/
theorem ordinaryExpansion : D.HasExpansion D.identityAction 1 D.degree := by
  have hfix : FixesPair D.i D.ν (Iso.refl G) := by
    simp [FixesPair, Preserves, SubgroupFunctor.comap_id]
  have htr := (based F G D.reductive D.torus D.i D.maximal D.ν D.generic _ hfix).2 D.identityAction
  rw [← D.identityOrbit_card]
  exact D.hasExpansion D.identityAction hfix htr continuous_const (fun _ _ => rfl) (fun _ _ => rfl)

include hθ hb hω hωΓ hωZ hs in
theorem continued_eq_integrated (f : tests F G) :
    D.continued b ω d₀ s f.val = D.integrated b ω s f.val := by
  have h : D.chamber.Continues d₀ (D.integrated b ω s f.val) (D.integrated b ω s f.val) :=
    ⟨(D.integrated_polynomial b hθ hb hω hωΓ hωZ hs f).2.1, 0, fun _ _ => rfl⟩
  exact h.polynomial_eq

/-- The actual integral on the canonical quotient as a complex linear functional. -/
def integralFunctional (t : V D.torus) : tests F G →ₗ[ℂ] ℂ :=
  (D.hasExpansion b hθ hb hω hωΓ hωZ).evaluation hs t

theorem integralFunctional_apply (t : V D.torus) (f : tests F G) :
    D.integralFunctional b hθ hb hω hωΓ hωZ hs t f = D.integrated b ω s f.val t :=
  congrFun (D.continued_eq_integrated b hθ hb hω hωΓ hωZ hs f) t

include hθ hb hω hωΓ hωZ in
/-- One finite set of classes works simultaneously for every parameter and every
test supported on the specified compact set. -/
theorem integrated_class_sum (Ω : Set A) (hΩ : IsCompact Ω) :
    ∃ S : Finset (Classes θ), ∀ f : tests F G, Function.support f.val ⊆ Ω →
      (∀ o : Classes θ, o ∉ S → D.integrated b ω o.val f.val = 0) ∧
      (∑ o ∈ S, D.integrated b ω o.val f.val) = D.integrated b ω Set.univ f.val := by
  obtain ⟨S,hS⟩ := (D.hasExpansion b hθ hb hω hωΓ hωZ).class_sum Ω hΩ
  refine ⟨S,fun f hsub => ?_⟩
  obtain ⟨hz,he⟩ := hS f.val f.property hsub
  have hc (o : Classes θ) := D.continued_eq_integrated b hθ hb hω hωΓ hωZ (.inr ⟨o,rfl⟩) f
  refine ⟨fun o ho => (hc o).symm.trans (hz o ho), ?_⟩
  exact (Finset.sum_congr rfl fun o _ => (hc o).symm).trans (he.trans
    (D.continued_eq_integrated b hθ hb hω hωΓ hωZ (.inl rfl) f))

end Langlands.TraceFormula.Ordinary.Truncation.Data
