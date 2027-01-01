import Langlands.TraceFormula.GeometricKernel.FlagTranslation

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

local notation "A" => AdelicGroupPoints F G
local notation "Z" => canonicalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
open TwistedParabolic.OrbitCones
local notation "Θ" => normOneTwist θ
local notation "δ" => regularPoint s
local notation "orb" => flagOrbitalFunction D.reductive D.maximal D.reflections b D.iwasawa D.restriction
local notation "O" => Subtype.val (regularClass s)

variable (D b s) (M : OrbitalMeasures θ (regularPoint s))
local notation "W" => normOneWeight D b s (Θ) M
variable (hθ hb) {ω : AdelicGroupPoints F G →* Circle} (hω : Continuous ω)
  (hΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  (hZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)

open Langlands.TraceFormula.Truncation

/-- A common extrapolation order for the polynomial continuation and the
pointwise orbital integrand attached to a regular class. -/
def regularExtrapolationOrder : ℕ :=
  max (Nat.card (Orbit b.perm)) (D.regularFlagCount b s)

include hθ hb

set_option maxHeartbeats 900000 in
theorem normOneWeight_extrapolate (p u : V D.torus) (x : H) {d : ℕ}
    (hd : D.regularFlagCount b s ≤ d) :
    extrapolate d (fun n => W (p + (n + 1) • u) x) = W p x := by
  obtain ⟨m⟩ := s.property
  obtain ⟨S⟩ := (torusSection_exists (identityComponent m.Z) m.torus).2
  obtain ⟨L⟩ := D.exists_flagMeasures b hθ hb s M
  simp only [D.normOneWeight_eq b s M,L.centralizerFlagWeight_eq (ω := 1) continuous_const
    (fun _ _ => rfl),extrapolate_const_mul,L.heightWeight_extrapolate m S p u x hd]

include hω hΓ

set_option maxHeartbeats 900000 in
theorem flagOrbitalFunction_extrapolate (f : A → ℂ) (p u : V D.torus) (q : LeftQuotient (C))
    {d : ℕ} (hd : D.regularFlagCount b s ≤ d) :
    extrapolate d (fun n => orb (p + (n + 1) • u) (δ) ω f M q) = orb p (δ) ω f M q := by
  simp only [D.flagOrbitalFunction_factor b hθ hb s M hω hΓ,extrapolate_mul,
    D.normOneWeight_extrapolate b hθ hb s M p u q.out hd]

include hZ

set_option maxHeartbeats 1200000 in
/-- Absolute convergence on the norm-one orbit and the weighted formula at
an arbitrary truncation parameter, in every twisted rank. -/
theorem integrated_regularFlagOrbital_all (f : tests F G) (p : V D.torus) :
    Integrable (orb p (δ) ω f.val M) M.orbital ∧
    D.integrated b ω (O) f.val p = D.regularFlagOrbital b ω s M f.val p := by
  obtain ⟨c,hc⟩ := D.integrated_regularFlagOrbital b hθ hb
  obtain ⟨u,hu⟩ := D.chamber.exists_step c p
  have h (k : ℕ) := (hc _ (hu k) ω hω hΓ hZ s M f).2
  have hp := (D.regularFlagOrbital_continues b hθ hb hω hΓ hZ s M f).1
  exact integral_of_extrapolate (d := D.regularExtrapolationOrder b s)
    (f := fun t => orb t (δ) ω f.val M) hp (le_max_left _ _) p u
    (fun n => (h n).1) (fun n => (h n).2)
    (fun q => D.flagOrbitalFunction_extrapolate b hθ hb s M hω hΓ f.val p u q (le_max_right _ _))

end Langlands.TraceFormula.Ordinary.Truncation.Data
