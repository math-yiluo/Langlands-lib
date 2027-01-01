import Langlands.TraceFormula.GeometricKernel.NormOneRegular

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

/-- The integrand for a restricted test with trivial character, with
an explicit twist on the norm-one group. -/
def normOneWeightedFunction (τ : H →* H) (M : normOneOrbitalMeasures τ (δ))
    (f : H → ℂ) (p : V D.torus) (q : LeftQuotient (twistedCentralizer τ (d₀))) : ℂ :=
  D.normOneWeight b s τ M p q.out * twistedOrbitFunction τ (d₀) f q

variable (hθ hb)

private theorem liftTest_average_eq (f : restrictions F G) :
    (fun x : H => GeometricKernel.Adelic.average D.reductive (liftTest D.reductive f).val x.val) =
      f.val := funext (average_liftTest D.reductive f)

include hθ hb in
set_option maxHeartbeats 1000000 in
theorem normOneWeightedFunction_mk (M : normOneOrbitalMeasures (Θ) (δ)) (f : H → ℂ)
    (p : V D.torus) (x : H) :
    D.normOneWeightedFunction b s (Θ) M f p (leftQuotientMap (twistedCentralizer (Θ) (d₀)) x) =
      D.normOneWeight b s (Θ) M p x * f (x⁻¹ * (d₀) * (Θ) x) := by
  rw [normOneWeightedFunction,D.normOneWeight_mk b hθ hb]
  rfl

set_option maxHeartbeats 1400000 in
theorem restricted_regular_rankOne (hr : Nat.card (Orbit b.perm) = 1) :
    Nonempty (normOneOrbitalMeasures (Θ) (δ)) ∧
    ∀ (M : normOneOrbitalMeasures (Θ) (δ)) (f : restrictions F G),
      Integrable (twistedOrbitFunction (Θ) (d₀) f.val) M.orbital ∧
      ∀ p, Integrable (D.normOneWeightedFunction b s (Θ) M f.val p) M.orbital ∧
        D.restrictedFunctional b hθ hb (sel s) p f =
          ∫ q, D.normOneWeightedFunction b s (Θ) M f.val p q ∂M.orbital := by
  obtain ⟨a,ha⟩ := Nat.card_eq_one_iff_exists.mp hr
  let : Unique (Orbit b.perm) := ⟨⟨a⟩,ha⟩
  refine ⟨regularOrbitalMeasures s D.reductive,fun M f => ⟨?_,fun p => ?_⟩⟩
  · have hi := D.integrable_regularNormOne b hθ hb s M (ω := 1) continuous_const
      (fun _ _ => rfl) (fun _ _ => rfl) (liftTest D.reductive f)
    simpa only [ellipticOrbitalFunction_one,D.liftTest_average_eq] using hi
  · rw [restrictedFunctional_apply]
    have hi := D.integrated_regularNormOne b hθ hb s M (ω := 1) continuous_const
      (fun _ _ => rfl) (fun _ _ => rfl) (liftTest D.reductive f) p
    simp only [regularFlagOrbital,flagOrbitalTerm,D.flagOrbitalFunction_factor b hθ hb s M
      (ω := 1) continuous_const (fun _ _ => rfl),ellipticOrbitalFunction_one,
      D.liftTest_average_eq] at hi
    exact hi

local notation "id₀" => MonoidHom.id (H)

set_option maxHeartbeats 1500000 in
theorem ordinary_regular_rankOne (s : Regular (Iso.refl G)) (hr : D.degree = 1) :
    Nonempty (normOneOrbitalMeasures (id₀) (regularPoint s)) ∧
    ∀ (M : normOneOrbitalMeasures (id₀) (regularPoint s)) (f : tests F G),
      Integrable (twistedOrbitFunction (id₀) (normOnePoint (regularPoint s))
        (restrictTest F G f)) M.orbital ∧
      Integrable (D.normOneWeightedFunction D.identityAction s (id₀) M (restrictTest F G f)
        D.origin) M.orbital ∧
      D.valueOn (regularClass s).val f.val = ∫ q,
        D.normOneWeightedFunction D.identityAction s (id₀) M (restrictTest F G f) D.origin q
          ∂M.orbital := by
  have e := D.restricted_regular_rankOne D.identityAction D.identity_fixesPair
    D.identity_transports s (D.identityOrbit_card.trans hr)
  rw [normOneTwist_refl] at e
  refine ⟨e.1,fun M f => ?_⟩
  obtain ⟨hi,ht⟩ := e.2 M ((restrictTest F G).rangeRestrict f)
  rw [← normOneEvaluation_apply D.ordinaryExpansion (sel s),← restrictedFunctional_identity]
  exact ⟨hi,ht D.origin⟩

end Langlands.TraceFormula.Ordinary.Truncation.Data
