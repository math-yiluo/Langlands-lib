import Langlands.TraceFormula.GeometricKernel.OrdinaryRankOne
import Langlands.TraceFormula.GeometricKernel.RegularExtrapolation
import Langlands.TraceFormula.GeometricKernel.RegularCentralizerBound

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  Endoscopy.SimultaneousTransfer QuotientIntegration BaseChange PositiveRealTorus
  ArthurParabolicSpaces Stabilization.TwistedElliptic AdelicSiegelFactors RepresentationGrowth

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : Data F G} {θ : G ≅ G} {b : BasedAction D.i D.ν θ}
  {hθ : FixesPair D.i D.ν θ} {hb : b.Transports} {s : Regular θ}

attribute [local instance] Data.mono centralizerTorusAffine componentAdelicTopology
attribute [local instance] leftQuotient_borelSpace
attribute [local instance high] leftQuotientMeasurableSpace

local notation "H" => normOneSubgroup F G
open TwistedParabolic.OrbitCones

local notation "Θ" => normOneTwist θ
local notation "δ" => regularPoint s
local notation "d₀" => normOnePoint (δ)
local notation "sel" s => Or.inr (Exists.intro (regularClass s) rfl)

variable (D b s)


local notation "Γ₁" => rationalNormOneSubgroup F G
local notation "W" => flagWeight D.reductive D.maximal D.reflections b D.iwasawa D.restriction

/-- The inner integrand of the rational weight for the restricted formula.
The endomorphism is explicit so that the identity twist can be substituted. -/
def normOneWeightDensity (τ : H →* H) (p : V D.torus) (x : H)
    (q : LeftQuotient (Subgroup.subgroupOf (Γ₁) (twistedCentralizer τ (d₀)))) : ℂ :=
  W p (δ).val (q.out.val.val * x.val)

theorem normOneWeight_eq_integral (τ : H →* H) (M : normOneOrbitalMeasures τ (δ))
    (p : V D.torus) (x : H) :
    D.normOneWeight b s τ M p x = ∫ q, D.normOneWeightDensity b s τ p x q ∂M.rational := rfl

variable (hθ hb)

include hθ hb in
set_option maxHeartbeats 1100000 in
theorem integrable_normOneWeightDensity (M : normOneOrbitalMeasures (Θ) (δ))
    (p : V D.torus) (x : H) :
    Integrable (D.normOneWeightDensity b s (Θ) p x) M.rational := by
  have hi := D.integrable_regularFlagDensity b hθ hb s M (ω := 1) continuous_const
    (fun _ _ => rfl) p x
  unfold centralizerFlagDensity at hi
  simp only [MonoidHom.one_apply,Circle.coe_one,one_mul] at hi
  exact hi

set_option maxHeartbeats 1400000 in
/-- Both integrals converge absolutely in every rank. The formula applies
to every restriction of a test function at every truncation parameter. -/
theorem restricted_regular_weighted :
    Nonempty (normOneOrbitalMeasures (Θ) (δ)) ∧
    ∀ (M : normOneOrbitalMeasures (Θ) (δ)) (f : restrictions F G) (p : V D.torus),
      (∀ x, Integrable (D.normOneWeightDensity b s (Θ) p x) M.rational) ∧
      Integrable (D.normOneWeightedFunction b s (Θ) M f.val p) M.orbital ∧
      D.restrictedFunctional b hθ hb (sel s) p f =
        ∫ q, D.normOneWeightedFunction b s (Θ) M f.val p q ∂M.orbital := by
  refine ⟨regularOrbitalMeasures s D.reductive,fun M f p =>
    ⟨D.integrable_normOneWeightDensity b hθ hb s M p,?_⟩⟩
  rw [restrictedFunctional_apply]
  have hi := D.integrated_regularFlagOrbital_all b hθ hb s M (ω := 1) continuous_const
    (fun _ _ => rfl) (fun _ _ => rfl) (liftTest D.reductive f) p
  have ha : (fun x : H => GeometricKernel.Adelic.average D.reductive
    (liftTest D.reductive f).val x.val) = f.val := funext (average_liftTest D.reductive f)
  simp only [regularFlagOrbital,flagOrbitalTerm,D.flagOrbitalFunction_factor b hθ hb s M
    (ω := 1) continuous_const (fun _ _ => rfl),ellipticOrbitalFunction_one,ha] at hi
  exact hi

include hθ hb in
set_option maxHeartbeats 1000000 in
theorem restricted_regular_weighted_polynomial (M : normOneOrbitalMeasures (Θ) (δ))
    (f : restrictions F G) :
    (fun p => ∫ q, D.normOneWeightedFunction b s (Θ) M f.val p q ∂M.orbital) ∈
      polynomialFunctions (V D.torus) (Nat.card (Orbit b.perm)) := by
  have he := (D.restricted_regular_weighted b hθ hb s).2 M f
  simp only [fun p => (he p).2.2.symm,restrictedFunctional_apply]
  exact (D.regularFlagOrbital_continues b hθ hb (ω := 1) continuous_const (fun _ _ => rfl)
    (fun _ _ => rfl) s M (liftTest D.reductive f)).1

local notation "id₀" => MonoidHom.id (H)

set_option maxHeartbeats 1400000 in
/-- Ordinary regular value at the truncation origin with explicitly
convergent inner and outer integrals, in arbitrary rank. -/
theorem ordinary_regular_weighted (s : Regular (Iso.refl G)) :
    Nonempty (normOneOrbitalMeasures (id₀) (regularPoint s)) ∧
    ∀ (M : normOneOrbitalMeasures (id₀) (regularPoint s)) (f : tests F G),
      (∀ x, Integrable (D.normOneWeightDensity D.identityAction s (id₀) D.origin x) M.rational) ∧
      Integrable (D.normOneWeightedFunction D.identityAction s (id₀) M (restrictTest F G f)
        D.origin) M.orbital ∧
      D.valueOn (regularClass s).val f.val = ∫ q,
        D.normOneWeightedFunction D.identityAction s (id₀) M (restrictTest F G f) D.origin q
          ∂M.orbital := by
  have e := D.restricted_regular_weighted D.identityAction D.identity_fixesPair
    D.identity_transports s
  rw [normOneTwist_refl] at e
  refine ⟨e.1,fun M f => ?_⟩
  rw [← normOneEvaluation_apply D.ordinaryExpansion (sel s),← restrictedFunctional_identity]
  exact e.2 M ((restrictTest F G).rangeRestrict f) D.origin

end Langlands.TraceFormula.Ordinary.Truncation.Data
