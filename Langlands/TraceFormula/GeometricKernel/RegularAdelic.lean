import Langlands.TraceFormula.GeometricKernel.RegularExtrapolation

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
local notation "τ" => adelicPointsIso F θ
local notation "d" => Subtype.val (regularPoint s)
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
local notation "B" => twistedCentralizer (τ) (d)
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "j" => jacobian θ
local notation "Y" => LeftQuotient (C)

local notation "μ" => CentreMeasures.fullOrbitMeasure T M
local notation "Φ" => regularWeightedFunction D b s M T

local notation "J" => integrated D b
local notation "O" => Subtype.val (regularClass s)

variable {ω : AdelicGroupPoints F G →* Circle} (hω : Continuous ω)
  (hΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  (hZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1) (hr : SplitRegular θ)

open Langlands.TraceFormula.Truncation

local notation "orb" => flagOrbitalFunction D.reductive D.maximal D.reflections b D.iwasawa D.restriction

variable (D b s M) in
/-- Full orbital term with rational weight, including the Jacobian for the
moving positive centre. -/
def regularWeightedIntegral (ω : A →* Circle) (f : A → ℂ) (p : V D.torus) : ℂ :=
  (j : ℂ) * ∫ q, Φ ω f p q ∂μ

theorem FlagMeasures.regularWeightedIntegral_eq (ω : A →* Circle) (f : A → ℂ) (p : V D.torus) :
    D.regularWeightedIntegral b s M T ω f p = L.fullOrbital T ω f p := by
  rw [regularWeightedIntegral,L.regularWeightedFunction_eq T,integral_const_mul]
  rfl

variable {f : AdelicGroupPoints F G → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)

include hω hΓ hf hc in
set_option maxHeartbeats 1200000 in
theorem FlagMeasures.integrable_heightOrbitalFunction (p : V D.torus) :
    Integrable (L.heightOrbitalFunction ω f p) M.orbital := by
  obtain ⟨c,hd⟩ := D.eventually_integrable_heightOrbitalFunction b hθ hb
  obtain ⟨u,hu⟩ := D.chamber.exists_step c p
  have hi (n : ℕ) : Integrable (orb (p + (n + 1) • u) (regularPoint s) ω f M) M.orbital := by
    rw [L.flagOrbitalFunction_eq hω hΓ]
    exact (hd _ (hu n) ω hω hΓ s M L f hf hc).const_mul _
  have h := (integral_extrapolate (D.regularFlagCount b s)
    (f := fun n => orb (p + (n + 1) • u) (regularPoint s) ω f M) hi).1
  simp only [D.flagOrbitalFunction_extrapolate b hθ hb s M hω hΓ f p u _ le_rfl] at h
  rw [L.flagOrbitalFunction_eq hω hΓ] at h
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
    (show (L.covolume : ℂ) ≠ 0 by exact_mod_cast L.covolume_pos.ne')) _).mp h

include hω hΓ hZ hr

include hf hc in
set_option maxHeartbeats 1000000 in
theorem FlagMeasures.fullOrbital_eq_flag (p : V D.torus) :
    Integrable (L.fullOrbitalFunction T ω f p) (μ) ∧
    L.fullOrbital T ω f p = D.regularFlagOrbital b ω s M f p := by
  have hi := L.integrable_heightOrbitalFunction hω hΓ
    (Complex.continuous_ofReal.comp hf.norm) (hc.norm.comp_left Complex.ofReal_zero) p
  obtain ⟨h,e⟩ := L.fullOrbital_eq_of_integrable T hω hZ hr hf hc p hi
  exact ⟨h,e.trans (L.heightOrbital_eq hω hΓ f p)⟩

theorem FlagMeasures.integrated_regularFullOrbital_all (f : tests F G) (p : V D.torus) :
    Integrable (L.fullOrbitalFunction T ω f.val p) (μ) ∧
    J ω (O) f.val p = L.fullOrbital T ω f.val p := by
  obtain ⟨hi,he⟩ := L.fullOrbital_eq_flag T hω hΓ hZ hr f.property.1.1 f.property.2.1 p
  exact ⟨hi,(D.integrated_regularFlagOrbital_all b hθ hb s M hω hΓ hZ f p).2.trans he.symm⟩

variable (D b hθ hb s M)
include hθ hb

set_option maxHeartbeats 1000000 in
theorem integrated_regularWeighted_all (f : tests F G) (p : V D.torus) :
    Integrable (Φ ω f.val p) (μ) ∧
    J ω (O) f.val p = D.regularWeightedIntegral b s M T ω f.val p := by
  obtain ⟨L⟩ := D.exists_flagMeasures b hθ hb s M
  obtain ⟨hi,he⟩ := L.integrated_regularFullOrbital_all T hω hΓ hZ hr f p
  rw [L.regularWeightedIntegral_eq T,L.regularWeightedFunction_eq T]
  exact ⟨hi.const_mul _,he⟩

end Langlands.TraceFormula.Ordinary.Truncation.Data
