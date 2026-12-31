import Langlands.TraceFormula.GeometricKernel.RankOneSlope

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

local notation "weight" => centralizerFlagWeight D.reductive D.maximal D.reflections b
  D.iwasawa D.restriction
local notation "φ" => regularOrbitFunction D s T
local notation "μ" => CentreMeasures.fullOrbitMeasure T M

variable (D b s M) in
/-- Full orbital integrand before splitting the rational covolume from
its centralizer integral. -/
def regularWeightedFunction (ω : A →* Circle) (f : A → ℂ) (p : V D.torus)
    (q : LeftQuotient (B)) : ℂ :=
  weight p (regularPoint s) 1 M ((e).symm q).2.out * φ ω f q

local notation "Φ" => regularWeightedFunction D b s M T

set_option maxHeartbeats 1000000 in
theorem FlagMeasures.regularWeightedFunction_eq (ω : A →* Circle) (f : A → ℂ) (p : V D.torus) :
    Φ ω f p = fun q => (L.covolume : ℂ) * L.fullOrbitalFunction T ω f p q := by
  funext q
  unfold regularWeightedFunction regularOrbitFunction fullOrbitalFunction fullHeightWeight
  rw [L.centralizerFlagWeight_eq (ω := 1) continuous_const (fun _ _ => rfl)]
  split <;> simp only [mul_zero,mul_assoc]

include L in
set_option maxHeartbeats 1100000 in
theorem FlagMeasures.regularWeightedFunction_mk (ω : A →* Circle) (f : A → ℂ) (p : V D.torus)
    (z : Z) (x : H) :
    Φ ω f p (leftQuotientMap (B) (z.val * x.val)) =
      weight p (regularPoint s) 1 M x * φ ω f (leftQuotientMap (B) (z.val * x.val)) := by
  rw [L.regularWeightedFunction_eq T, L.centralizerFlagWeight_eq (ω := 1) continuous_const
    (fun _ _ => rfl)]
  simp only [fullOrbitalFunction,regularOrbitFunction,L.fullHeightWeight_mk]
  split <;> simp only [mul_zero,mul_assoc]

variable [Unique (Orbit b.perm)]
local notation "ω₁" => orbitWeight D.reductive D.maximal D.reflections b.perm default
local notation "c₁" => regularSlope D b s M
local notation "J" => integrated D b
local notation "O" => Subtype.val (regularClass s)

variable (D b hθ hb s M)
include hθ hb

set_option maxHeartbeats 1200000 in
theorem regularWeightedFunction_sub (ω : A →* Circle) (f : A → ℂ) (p u : V D.torus) :
    Φ ω f (p + u) - Φ ω f p = fun q => (c₁ : ℂ) * ω₁ u * φ ω f q := by
  funext q
  simp only [Pi.sub_apply,regularWeightedFunction,
    D.centralizerFlagWeight_rankOne_add b hθ hb s M,add_mul,add_sub_cancel_left]

variable {ω : AdelicGroupPoints F G →* Circle} (hω : Continuous ω)
  (hΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  (hZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1) (hr : SplitRegular θ)
include hω hΓ hZ hr

set_option maxHeartbeats 1600000 in
/-- At every parameter the integrated regular class is the full weighted
orbital integral in the original rational normalization. -/
theorem integrated_regularWeighted (f : tests F G) (p : V D.torus) :
    Integrable (Φ ω f.val p) (μ) ∧
      J ω (O) f.val p = (j : ℂ) * ∫ q, Φ ω f.val p q ∂μ := by
  obtain ⟨L⟩ := D.exists_flagMeasures b hθ hb s M
  rw [L.regularWeightedFunction_eq T,integral_const_mul]
  by_cases he : D.IsEllipticSelection b (O)
  · obtain ⟨_,hi,hp⟩ := D.integrated_regularElliptic b hθ hb s M T he hω hΓ hZ hr f
    rw [← integral_const_mul]
    simp only [L.fullOrbitalFunction_elliptic T he]
    refine ⟨hi.const_mul _,?_⟩
    rw [hp,regularOrbitIntegral,integral_const_mul,mul_left_comm]
  obtain ⟨m⟩ := s.property
  obtain ⟨S⟩ := (torusSection_exists (identityComponent m.Z) m.torus).2
  have : Nontrivial (centralizerParameter s m) := not_subsingleton_iff_nontrivial.mp
    (mt (D.regular_elliptic_iff_subsingleton b hθ hb s m).mpr he)
  obtain ⟨P⟩ := D.nonempty_rankOnePair b hθ hb s m S
  let : MeasurableSpace (centralizerParameter s m) := borel _
  let : BorelSpace (centralizerParameter s m) := ⟨rfl⟩
  have heq : L.fullOrbitalFunction T ω f.val p = L.rankOneOrbitalFunction T m S P ω f.val p := by
    funext q
    unfold FlagMeasures.fullOrbitalFunction FlagMeasures.fullHeightWeight
      FlagMeasures.rankOneOrbitalFunction
    rw [L.heightWeight_rankOne m S P]
  rw [heq]
  obtain ⟨hi,hp⟩ := L.integrated_regularRankOneOrbital T m S P hω hΓ hZ hr f p
  exact ⟨hi.const_mul _,hp⟩

set_option maxHeartbeats 1200000 in
/-- Absolute convergence of the integral without the truncation weight,
including nonelliptic regular classes. -/
theorem integrable_regularOrbitFunction (f : tests F G) : Integrable (φ ω f.val) (μ) := by
  rcases D.regularSlope_dichotomy b hθ hb s M with ⟨he,_⟩ | ⟨_,hc⟩
  · exact (D.integrated_regularElliptic b hθ hb s M T he hω hΓ hZ hr f).2.1
  have hi (p) := (D.integrated_regularWeighted b hθ hb s M T hω hΓ hZ hr f p).1
  have hsub := (hi (0 + D.rankOneUnit b)).sub (hi 0)
  rw [D.regularWeightedFunction_sub b hθ hb s M T,D.orbitWeight_rankOneUnit,
    Complex.ofReal_one,mul_one] at hsub
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
    (show (c₁ : ℂ) ≠ 0 by exact_mod_cast hc.ne')) _).mp hsub

set_option maxHeartbeats 1200000 in
/-- The linear part of the integrated class is the unweighted orbital
integral times the real slope and the orbit weight. -/
theorem integrated_regular_add (f : tests F G) (p u : V D.torus) :
    J ω (O) f.val (p + u) = J ω (O) f.val p +
      (c₁ : ℂ) * ω₁ u * D.regularOrbitIntegral s T M ω f.val := by
  obtain ⟨hi,hp⟩ := D.integrated_regularWeighted b hθ hb s M T hω hΓ hZ hr f p
  obtain ⟨hi',hp'⟩ := D.integrated_regularWeighted b hθ hb s M T hω hΓ hZ hr f (p + u)
  apply sub_eq_iff_eq_add'.mp
  rw [hp',hp,← mul_sub,← integral_sub hi' hi]
  change (j : ℂ) * (∫ q, (Φ ω f.val (p + u) - Φ ω f.val p) q ∂μ) = _
  rw [D.regularWeightedFunction_sub b hθ hb s M T,integral_const_mul,
    regularOrbitIntegral,mul_left_comm]

end Langlands.TraceFormula.Ordinary.Truncation.Data
