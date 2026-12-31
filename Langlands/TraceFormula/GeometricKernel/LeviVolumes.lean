import Langlands.TraceFormula.GeometricKernel.LeviCells
import Langlands.TraceFormula.GeometricKernel.FullOrbital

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
  {M : OrbitalMeasures θ (regularPoint s)} (L : D.FlagMeasures b hθ hb s M)
  (T : CentreMeasures D.reductive θ)

attribute [local instance] Data.mono centralizerTorusAffine componentAdelicTopology
attribute [local instance] leftQuotient_borelSpace
attribute [local instance high] leftQuotientMeasurableSpace

local notation "A" => AdelicGroupPoints F G
local notation "Z" => canonicalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "Q" => LeftQuotient (fixedPositiveCentre θ)
local notation "τ" => adelicPointsIso F θ
local notation "d" => Subtype.val (regularPoint s)
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
local notation "B" => twistedCentralizer (τ) (d)
local notation "e" => fullOrbitProduct D.reductive θ (regularPoint s)
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "j" => jacobian θ
local notation "Y" => LeftQuotient (C)

variable (m : RegularModel θ s.val) (S : TorusSection (identityComponent m.Z))
  [MeasurableSpace (centralizerParameter s m)] [BorelSpace (centralizerParameter s m)]

local notation "E" => centralizerParameter s m
local notation "a₀" => leviCuts D b hθ hb s m S
local notation "w₀" => leviCellCoefficient D b hθ hb s

/-- Signed sum of volumes of the cells for rational twisted Levi classes.
Only cells with nonzero alternating coefficient enter the sum. -/
def FlagMeasures.leviVolumes (p : V D.torus) (x : H) : ℂ :=
  letI := D.finite_leviWall b hθ hb s
  (a₀ p x).volumeSum (w₀) (L.parameterMeasure m S)

omit [BorelSpace (centralizerParameter s m)] in
theorem FlagMeasures.leviVolumes_independent (S' : TorusSection (identityComponent m.Z)) :
    L.leviVolumes m S = L.leviVolumes m S' := by
  funext p x
  unfold leviVolumes
  rw [D.leviCuts_independent b hθ hb s m S p x S',L.parameterMeasure_independent m S S']

set_option maxHeartbeats 900000 in
theorem FlagMeasures.heightWeight_eq_leviVolumes (p : V D.torus) (x : H)
    {K : Set (E)} (hK : IsCompact K)
    (hs : Function.support (D.parameterDensity b s m S 1 p x) ⊆ K) :
    Integrable (D.parameterDensity b s m S 1 p x) (L.parameterMeasure m S) ∧
    L.heightWeight 1 p x = L.leviVolumes m S p x := by
  let := D.finite_leviWall b hθ hb s
  have := L.parameterMeasure_haar m S
  rw [L.heightWeight_eq_integral m S (ω := 1) (fun _ _ => rfl)]
  rw [D.parameterDensity_one_eq_leviCells b hθ hb] at hs ⊢
  exact (a₀ p x).integral_eq_volumeSum (w₀) (L.parameterMeasure m S) hK hs

variable (D b hθ hb) in
include hθ hb in
set_option maxHeartbeats 1000000 in
/-- The signed cell volume formula is valid at every argument with a common
depth threshold. All cells use the measure transported from the centralizer quotient. -/
theorem eventually_heightWeight_eq_leviVolumes :
    ∃ c : ℝ, ∀ p : V D.torus, D.chamber.Deep c p →
    ∀ (s : Regular θ) (M : OrbitalMeasures θ (regularPoint s))
      (L : D.FlagMeasures b hθ hb s M)
      (m : RegularModel θ s.val) (S : TorusSection (identityComponent m.Z))
      [MeasurableSpace (centralizerParameter s m)] [BorelSpace (centralizerParameter s m)]
      (x : H), Integrable (D.parameterDensity b s m S 1 p x) (L.parameterMeasure m S) ∧
      L.heightWeight 1 p x = L.leviVolumes m S p x := by
  obtain ⟨c,hc⟩ := D.parameterDensity_compact_bound b hθ hb
  refine ⟨c,?_⟩
  intro p hp s M L m S _ _ x
  obtain ⟨K,hK,_,h⟩ := hc p hp s m {x} isCompact_singleton
  exact L.heightWeight_eq_leviVolumes m S p x hK (h S 1 x rfl).1

/-- The full quotient integrand with the signed volumes of rational Levi cells. -/
def FlagMeasures.leviOrbitalFunction (ω : A →* Circle) (f : A → ℂ) (p : V D.torus)
    (q : LeftQuotient (B)) : ℂ :=
  if ∀ a : B, ω a.val = 1 then
    L.leviVolumes m S p ((e).symm q).2.out * (ω q.out : ℂ) *
      T.fixedAverage f (q.out⁻¹ * (d) * (τ) q.out)
  else 0

/-- Regular orbital term with the Jacobian and centralizer covolume outside. -/
def FlagMeasures.leviOrbital (ω : A →* Circle) (f : A → ℂ) (p : V D.torus) : ℂ :=
  (j : ℂ) * ((L.covolume : ℂ) * ∫ q, L.leviOrbitalFunction T m S ω f p q ∂T.fullOrbitMeasure M)

variable (D b hθ hb) in
include hθ hb in
set_option maxHeartbeats 1400000 in
/-- The full orbital integral in the regular class is absolutely convergent with
weight given by finitely many signed cell volumes. -/
theorem integrated_regularLeviOrbital (hr : SplitRegular θ) :
    ∃ c : ℝ, ∀ p : V D.torus, D.chamber.Deep c p →
    ∀ ω : A →* Circle, Continuous ω → (∀ a ∈ Γ, ω a = 1) → (∀ a ∈ Z, ω a = 1) →
    ∀ (s : Regular θ) (M : OrbitalMeasures θ (regularPoint s))
      (L : D.FlagMeasures b hθ hb s M) (T : CentreMeasures D.reductive θ)
      (m : RegularModel θ s.val) (S : TorusSection (identityComponent m.Z))
      [MeasurableSpace (centralizerParameter s m)] [BorelSpace (centralizerParameter s m)]
      (f : tests F G),
    Integrable (L.leviOrbitalFunction T m S ω f.val p) (T.fullOrbitMeasure M) ∧
    D.integrated b ω (regularClass s).val f.val p = L.leviOrbital T m S ω f.val p := by
  obtain ⟨c₁,h₁⟩ := D.eventually_heightWeight_eq_leviVolumes b hθ hb
  obtain ⟨c₂,h₂⟩ := D.integrated_regularFullOrbital b hθ hb hr
  refine ⟨max c₁ c₂,?_⟩
  intro p hp ω hω hΓ hZ s M L T m S _ _ f
  have he : L.fullOrbitalFunction T ω f.val p = L.leviOrbitalFunction T m S ω f.val p := by
    funext q
    unfold FlagMeasures.fullOrbitalFunction FlagMeasures.fullHeightWeight
      FlagMeasures.leviOrbitalFunction
    rw [(h₁ p (hp.mono (le_max_left _ _)) s M L m S _).2]
  unfold FlagMeasures.leviOrbital
  rw [← he]
  exact h₂ p (hp.mono (le_max_right _ _)) ω hω hΓ hZ s M L T f

set_option maxHeartbeats 900000 in
theorem FlagMeasures.leviOrbital_continues {ω : A →* Circle} (hω : Continuous ω)
    (hΓ : ∀ a ∈ Γ, ω a = 1) (hZ : ∀ a ∈ Z, ω a = 1) (hr : SplitRegular θ) (f : tests F G) :
    D.chamber.Continues (Nat.card (Orbit b.perm)) (L.leviOrbital T m S ω f.val)
      (D.integrated b ω (regularClass s).val f.val) := by
  obtain ⟨c,hc⟩ := D.integrated_regularLeviOrbital b hθ hb hr
  exact ⟨(L.fullOrbital_continues T hω hΓ hZ hr f).1,
    c,fun p hp => (hc p hp ω hω hΓ hZ s M L T m S f).2.symm⟩

end Langlands.TraceFormula.Ordinary.Truncation.Data
