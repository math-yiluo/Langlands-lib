import Langlands.TraceFormula.GeometricKernel.RegularDisplacement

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

open TwistedParabolic.OrbitCones

local notation "φ" => regularOrbitFunction D s T
local notation "μ" => CentreMeasures.fullOrbitMeasure T M
local notation "O" => Subtype.val (regularClass s)
local notation "ι" => conjugation D.reductive θ
local notation "C₀" => conjugateTest (ContinuousMulEquiv.toMulEquiv (τ))

variable (D s M)

theorem regularOrbitFunction_one (f : A → ℂ) :
    φ 1 f = twistedOrbitFunction (τ) (d) (T.fixedAverage f) := by
  funext q
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  change φ 1 f (leftQuotientMap (B) x) = T.fixedAverage f (x⁻¹ * (d) * τ x)
  rw [D.regularOrbitFunction_mk]
  simp

theorem regularOrbitIntegral_one (f : A → ℂ) :
    D.regularOrbitIntegral s T M 1 f =
      (j : ℂ) * twistedOrbitalIntegral (τ) (d) (μ) (T.fixedAverage f) := by
  rw [regularOrbitIntegral,D.regularOrbitFunction_one]
  rfl

set_option maxHeartbeats 900000 in
theorem fixedAverage_conjugate (z : A) (f : A → ℂ) (y : A) :
    T.fixedAverage (C₀ z f) y = T.fixedAverage f (z * y * (τ z)⁻¹) := by
  unfold CentreMeasures.fixedAverage
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  change f (z * (u.val.val * y) * (τ z)⁻¹) = f (u.val.val * (z * y * (τ z)⁻¹))
  rw [← mul_assoc, Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G u.val.property) z]
  simp only [mul_assoc]

set_option maxHeartbeats 900000 in
theorem regularOrbitFunction_conjugate (ω : A →* Circle) (z : A) (f : A → ℂ)
    (q : LeftQuotient (B)) :
    φ ω (C₀ z f) (rightTranslate (B) z q) = (ω z : ℂ) * φ ω f q := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  change φ ω (C₀ z f) (leftQuotientMap (B) (x * z)) =
    (ω z : ℂ) * φ ω f (leftQuotientMap (B) x)
  rw [D.regularOrbitFunction_mk, D.regularOrbitFunction_mk]
  split
  · rw [D.fixedAverage_conjugate T,map_mul ω,Circle.coe_mul,map_mul (τ),mul_inv_rev]
    rw [show z * (z⁻¹ * x⁻¹ * (d) * (τ x * τ z)) * (τ z)⁻¹ = x⁻¹ * (d) * τ x by group]
    ring
  · simp

set_option maxHeartbeats 1100000 in
/-- Equivariance on the full quotient under pullback by twisted conjugation. -/
theorem regularOrbitIntegral_conjugate (ω : A →* Circle) (z : A) (f : A → ℂ) :
    D.regularOrbitIntegral s T M ω (C₀ z f) = (ω z : ℂ) * D.regularOrbitIntegral s T M ω f := by
  have h := ((T.fullOrbitMeasure_compatible M).right_invariant z).integral_comp
    (rightTranslate (B) z).toMeasurableEquiv.measurableEmbedding (φ ω (C₀ z f))
  unfold regularOrbitIntegral
  rw [← h]
  simp only [D.regularOrbitFunction_conjugate,integral_const_mul,mul_left_comm (ω z : ℂ)]

variable (b hθ hb) [Unique (Orbit b.perm)] {ω : AdelicGroupPoints F G →* Circle}
  (hω : Continuous ω) (hΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  (hZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1) (hr : SplitRegular θ)

local notation "hs₀" => Or.inr (Exists.intro (regularClass s) rfl)
local notation "J" => integralFunctional D b hθ hb hω hΓ hZ hs₀
local notation "ω₁" => orbitWeight D.reductive D.maximal D.reflections b.perm default

/-- The coefficient of the unique orbit weight, defined directly on the
adelic test space without a choice of orbital or centre measures. -/
def regularLinearTerm : tests F G →ₗ[ℂ] ℂ :=
  J (D.rankOneUnit b) - J 0

local notation "a₁" => regularLinearTerm D b hθ hb s hω hΓ hZ

include hr in
set_option maxHeartbeats 1000000 in
theorem regularLinearTerm_eq (f : tests F G) :
    a₁ f = (D.regularSlope b s M : ℂ) * D.regularOrbitIntegral s T M ω f.val := by
  have h := D.integrated_regular_add b hθ hb s M T hω hΓ hZ hr f 0 (D.rankOneUnit b)
  rw [zero_add,D.orbitWeight_rankOneUnit,Complex.ofReal_one,mul_one] at h
  rw [regularLinearTerm,LinearMap.sub_apply,integralFunctional_apply,integralFunctional_apply,h,
    add_sub_cancel_left]

include hr in
set_option maxHeartbeats 1200000 in
theorem integralFunctional_regular_affine (p : V D.torus) :
    J p = J 0 + (ω₁ p : ℂ) • (a₁) := by
  obtain ⟨M⟩ := regularOrbitalMeasures s D.reductive
  obtain ⟨T⟩ := nonempty_centreMeasures D.reductive θ
  apply LinearMap.ext
  intro f
  rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    D.regularLinearTerm_eq b hθ hb s M T hω hΓ hZ hr, integralFunctional_apply,integralFunctional_apply]
  simpa only [zero_add,mul_assoc,mul_left_comm (ω₁ p : ℂ)] using
    D.integrated_regular_add b hθ hb s M T hω hΓ hZ hr f 0 p

include hr in
set_option maxHeartbeats 1200000 in
theorem regularLinearTerm_conjugation (z : A) (f : tests F G) :
    a₁ (ι z f) = (ω z : ℂ) * a₁ f := by
  obtain ⟨M⟩ := regularOrbitalMeasures s D.reductive
  obtain ⟨T⟩ := nonempty_centreMeasures D.reductive θ
  rw [D.regularLinearTerm_eq b hθ hb s M T hω hΓ hZ hr,
    D.regularLinearTerm_eq b hθ hb s M T hω hΓ hZ hr,
    show (ι z f).val = C₀ z f.val from rfl, D.regularOrbitIntegral_conjugate,mul_left_comm]

include hr in
theorem regular_conjugation_defect (p : V D.torus) (z : A) (f : tests F G) :
    J p (ι z f) - (ω z : ℂ) * J p f = J 0 (ι z f) - (ω z : ℂ) * J 0 f := by
  rw [D.integralFunctional_regular_affine b hθ hb s hω hΓ hZ hr p]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    D.regularLinearTerm_conjugation b hθ hb s hω hΓ hZ hr]
  ring

include hr in
set_option maxHeartbeats 1200000 in
/-- At the trivial character the coefficient uses the ordinary full
twisted orbital integral of the fixed-centre average. -/
theorem regularLinearTerm_one (f : tests F G) :
    Integrable (twistedOrbitFunction (τ) (d) (T.fixedAverage f.val)) (μ) ∧
    D.regularLinearTerm b hθ hb s (ω := 1) continuous_const (fun _ _ => rfl) (fun _ _ => rfl) f =
      (D.regularSlope b s M : ℂ) *
        ((j : ℂ) * twistedOrbitalIntegral (τ) (d) (μ) (T.fixedAverage f.val)) := by
  constructor
  · rw [← D.regularOrbitFunction_one s T]
    exact D.integrable_regularOrbitFunction b hθ hb s M T (ω := 1) continuous_const
      (fun _ _ => rfl) (fun _ _ => rfl) hr f
  · rw [D.regularLinearTerm_eq b hθ hb s M T (ω := 1) continuous_const
      (fun _ _ => rfl) (fun _ _ => rfl) hr,D.regularOrbitIntegral_one]

end Langlands.TraceFormula.Ordinary.Truncation.Data
