import Langlands.TraceFormula.GeometricKernel.FlagIntegral
import Langlands.TraceFormula.GeometricKernel.RegularComparison

/-! # Rational centralizer expression for a regular class -/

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
local notation "H" => canonicalRationalSubgroup F G
local notation "X" => CanonicalQuotient F G
local notation "dm" => canonicalMeasure F G
local notation "dm₁" => normOneRationalQuotientHaarMeasure F G
local notation "N₁" => normOneSubgroup F G
local notation "Γ₁" => rationalNormOneSubgroup F G
local notation "B₀" => LeftCosetSpace.fundamentalDomain (Γ₁) (isDiscrete_rationalNormOneSubgroup F G)
local notation "mH" => (Measure.haar : Measure (N₁))
local notation "k'" => quotientRationalDiagonal D.reductive D.maximal D.reflections b D.iwasawa D.restriction
local notation "I'" => rationalIntegral D.reductive D.maximal D.reflections b D.iwasawa D.restriction
local notation "u" => flagSummand D.reductive D.maximal D.reflections b D.iwasawa D.restriction
local notation "d₀" => Nat.card (Orbit b.perm)

/-- Flag integral as a function of the truncation parameter, evaluated
at the rational point of a regular class. -/
def regularFlag (ω : A →* Circle) (s : Regular θ) (f : A → ℂ) (p : V D.torus) : ℂ :=
  flagIntegral D.reductive D.maximal D.reflections b D.iwasawa D.restriction p ω f (regularPoint s).val

variable (hθ : FixesPair D.i D.ν θ) (hb : b.Transports)

include hb in
set_option maxHeartbeats 1000000 in
private theorem regular_fundamental (p : V D.torus) (ω : A →* Circle) (hω : Continuous ω)
    (hΓ : ∀ a ∈ Γ, ω a = 1) (hZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
    (s : Regular θ) (f : tests F G) (hint : Integrable (k' p ω f.val (regularClass s).val) dm) :
    I' p ω f.val (regularClass s).val =
      ∫ x in B₀, ∑' q : RationalCosets θ (regularPoint s).val,
        u p ω f.val (regularPoint s).val (q.out.val * x.val) ∂mH := by
  let : BorelSpace X := canonicalQuotient_borelSpace F G centralSplitTorusCharacter D.reductive
  let e := (canonicalNormOneQuotientHomeomorph F G D.reductive).toMeasurableEquiv
  have he : MeasurePreserving e dm₁ dm :=
    measurePreserving_canonicalNormOneQuotientHomeomorph F G D.reductive
  let g := k' p ω f.val (regularClass s).val
  have hm : AEStronglyMeasurable (fun q => g (e q)) dm₁ :=
    hint.aestronglyMeasurable.comp_measurePreserving he
  change (∫ q, g q ∂dm) = _
  rw [← he.integral_comp' g]
  refine (LeftCosetSpace.integral_quotientMeasure (Γ₁) (mH) (B₀) _ hm).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hx : e (LeftCosetSpace.mk (Γ₁) x) = LeftCosetSpace.mk H x.val := by
    change canonicalNormOneQuotientHomeomorph F G D.reductive (LeftCosetSpace.mk (Γ₁) x) = _
    rw [coe_canonicalNormOneQuotientHomeomorph]
    rfl
  change g (e (LeftCosetSpace.mk (Γ₁) x)) = _
  rw [hx]
  have hf := f.property.1.1
  have hc := f.property.2.1
  exact ((rationalDiagonal_descent D.reductive D.maximal D.generic D.reflections b
    D.iwasawa D.restriction hb p ω hω hΓ hZ f.val hf hc (regularClass s)).2.2 x.val).trans
      (rationalDiagonal_regular D.reductive D.maximal D.generic D.reflections b
        D.iwasawa D.restriction hΓ hb p s hf hc x.val)

include hθ hb in
set_option maxHeartbeats 1500000 in
/-- A common deep chamber gives an absolutely convergent rational
centralizer integral for every regular geometric term. -/
theorem integrated_regularFlag :
    ∃ c : ℝ, ∀ p : V D.torus, D.chamber.Deep c p →
    ∀ ω : A →* Circle, Continuous ω → (∀ a ∈ Γ, ω a = 1) → (∀ a ∈ canonicalSubgroup F G, ω a = 1) →
    ∀ (s : Regular θ) (f : tests F G),
    let d := (regularPoint s).val
    let g := fun q : LeftCosetSpace (rationalStabilizer θ d) => u p ω f.val d q.out.val
    HasCompactSupport g ∧ Integrable g (rationalOrbitMeasure θ d) ∧
    (∫⁻ x in B₀, ∑' q : RationalCosets θ d, ‖u p ω f.val d (q.out.val * x.val)‖ₑ ∂mH) ≠ ⊤ ∧
    D.integrated b ω (regularClass s).val f.val p = D.regularFlag b ω s f.val p := by
  obtain ⟨C₀,T₀,hCK,hcov⟩ := iwasawaSiegelCovering F G D.torus D.i D.ν D.reductive
    D.maximal D.generic D.K D.iwasawa D.restriction
  have hrel := (iwasawaSiegelPartitionStatement_of_reduction parabolicSpacesComparison
    iwasawaSiegelReduction F G D.torus D.i D.ν D.reductive D.maximal D.generic D.reflections
    D.K D.iwasawa D.restriction).2
  obtain ⟨c₁,hred⟩ := exists_flagReduction D.reductive D.maximal D.generic D.reflections b
    D.iwasawa D.restriction C₀ hCK T₀ hθ hb hcov hrel
  obtain ⟨c₂,hcmp⟩ := D.integrated_regular b hθ hb
  refine ⟨max c₁ c₂,?_⟩
  intro p hp ω hω hΓ hZ s f d g
  have hf := f.property.1.1
  have hc := f.property.2.1
  obtain ⟨E⟩ := hred p (fun a ha => (hp.mono (le_max_left _ _)) ⟨a,ha⟩) (tsupport f.val) hc
  have hd : d ∈ Γ := (regularPoint s).property
  obtain ⟨hs,-,hi⟩ := E.integrable D.generic hd hb hω hΓ hf hc (subset_tsupport f.val)
  obtain ⟨hfin,-,hu⟩ := E.unfold D.generic hd hb hω hΓ hf hc (subset_tsupport f.val)
  obtain ⟨-,-,hint,he⟩ := hcmp p (hp.mono (le_max_right _ _)) ω hω hΓ hZ s f
  exact ⟨hs,hi,hfin,he.trans ((D.regular_fundamental b hb p ω hω hΓ hZ s f hint).trans hu)⟩

include hθ hb in
/-- At every parameter, including outside the deep chamber, the original
regular integral is the polynomial continuation of the flag integral. -/
theorem regularFlag_continues {ω : A →* Circle} (hω : Continuous ω)
    (hΓ : ∀ a ∈ Γ, ω a = 1) (hZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
    (s : Regular θ) (f : tests F G) :
    D.chamber.Continues d₀ (D.regularFlag b ω s f.val) (D.integrated b ω (regularClass s).val f.val) := by
  obtain ⟨c,hc⟩ := D.integrated_regularFlag b hθ hb
  exact ⟨(D.integrated_polynomial b hθ hb hω hΓ hZ (.inr ⟨regularClass s,rfl⟩) f).2.1,
    c,fun p hp => (hc p hp ω hω hΓ hZ s f).2.2.2.symm⟩

end Langlands.TraceFormula.Ordinary.Truncation.Data
