import Langlands.TraceFormula.GeometricKernel.RegularLinearTerm
import Langlands.TraceFormula.GeometricKernel.RestrictedOrbital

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
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
open TwistedParabolic.OrbitCones

local notation "w₀" => flagWeight D.reductive D.maximal D.reflections b D.iwasawa D.restriction
local notation "Θ" => normOneTwist θ
local notation "δ" => regularPoint s
local notation "d₀" => normOnePoint (δ)
local notation "orb" => flagOrbitalFunction D.reductive D.maximal D.reflections b D.iwasawa D.restriction
local notation "weight" => centralizerFlagWeight D.reductive D.maximal D.reflections b
  D.iwasawa D.restriction
local notation "φ" => ellipticOrbitalFunction D.reductive θ (δ)
local notation "O" => Subtype.val (regularClass s)

variable (D b s) (M : OrbitalMeasures θ (regularPoint s))

/-- Weight before multiplication by the orbit function. Keeping the
group endomorphism explicit permits transport to the identity twist. -/
def normOneWeight (τ : H →* H) (N : normOneOrbitalMeasures τ (δ))
    (p : V D.torus) (x : H) : ℂ :=
  ∫ q, w₀ p (δ).val (q.out.val.val * x.val) ∂N.rational

local notation "W" => normOneWeight D b s (Θ) M

theorem normOneWeight_eq (p : V D.torus) (x : H) :
    W p x = weight p (δ) 1 M x := by
  simp [normOneWeight,centralizerFlagWeight,fiberWeight]

variable (hθ hb) {ω : AdelicGroupPoints F G →* Circle} (hω : Continuous ω)
  (hΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  (hZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)

include hθ hb in
theorem normOneWeight_mk (p : V D.torus) (x : H) :
    W p (leftQuotientMap (C) x).out = W p x := by
  obtain ⟨L⟩ := D.exists_flagMeasures b hθ hb s M
  simp only [D.normOneWeight_eq b s M,L.centralizerFlagWeight_eq (ω := 1) continuous_const
    (fun _ _ => rfl)]
  exact congrArg ((L.covolume : ℂ) * ·) (LeftCosetSpace.apply_out_mk (C)
    (f := L.heightWeight 1 p) (fun a ha => L.heightWeight_one_mul p ⟨a,ha⟩) x)

include hθ hb hω hΓ in
set_option maxHeartbeats 1200000 in
theorem flagOrbitalFunction_factor (f : A → ℂ) (p : V D.torus) :
    orb p (δ) ω f M = fun q => W p q.out * φ ω f q := by
  obtain ⟨L⟩ := D.exists_flagMeasures b hθ hb s M
  funext q
  obtain ⟨x,rfl⟩ := (leftQuotient_isOpenQuotientMap (C)).surjective q
  rw [flagOrbitalFunction_mk D.reductive D.maximal D.generic D.reflections b D.iwasawa
    D.restriction p (δ) ω f M hb hΓ x,D.normOneWeight_mk b hθ hb s M,
    D.normOneWeight_eq,L.centralizerFlagWeight_eq hω hΓ,L.centralizerFlagWeight_eq
    (ω := 1) continuous_const (fun _ _ => rfl),L.heightWeight_character,ellipticOrbitalFunction_mk]
  split <;> simp

variable [Unique (Orbit b.perm)]
local notation "ω₁" => orbitWeight D.reductive D.maximal D.reflections b.perm default
local notation "c₁" => regularSlope D b s M
local notation "J" => integrated D b
include hθ hb hω hΓ

set_option maxHeartbeats 1000000 in
theorem flagOrbitalFunction_sub (f : A → ℂ) (p u : V D.torus) :
    orb (p + u) (δ) ω f M - orb p (δ) ω f M = fun q => (c₁ : ℂ) * ω₁ u * φ ω f q := by
  funext q
  simp only [Pi.sub_apply,D.flagOrbitalFunction_factor b hθ hb s M hω hΓ,
    D.normOneWeight_eq b s M,D.centralizerFlagWeight_rankOne_add b hθ hb s M,add_mul,
    add_sub_cancel_left]

include hZ

set_option maxHeartbeats 1500000 in
/-- The norm-one weighted orbital formula in twisted rank one requires
no regularity hypothesis on the action on the split centre. -/
theorem integrated_regularNormOne (f : tests F G) (p : V D.torus) :
    Integrable (orb p (δ) ω f.val M) M.orbital ∧
    J ω (O) f.val p = D.regularFlagOrbital b ω s M f.val p := by
  obtain ⟨c,hc⟩ := D.integrated_regularFlagOrbital b hθ hb
  obtain ⟨u,hu⟩ := D.chamber.exists_step c p
  have h (k : ℕ) := (hc _ (hu k) ω hω hΓ hZ s M f).2
  have hp := (D.regularFlagOrbital_continues b hθ hb hω hΓ hZ s M f).1
  rw [show Nat.card (Orbit b.perm) = 1 by simp] at hp
  have he := TraceFormula.Truncation.extrapolate_eq hp p u
    (fun k => D.regularFlagOrbital b ω s M f.val (p + (k + 1) • u)) (fun k _ => (h k).2.symm)
  have h₁ := (h 0).1
  have h₂ := (h 1).1
  simp only [TraceFormula.Truncation.extrapolate,zero_add,add_smul,one_smul,← add_assoc] at he h₁ h₂
  have hsub := (D.flagOrbitalFunction_sub b hθ hb s M hω hΓ f.val p u).trans
    (D.flagOrbitalFunction_sub b hθ hb s M hω hΓ f.val (p + u) u).symm
  have hf := congrArg (orb (p + u) (δ) ω f.val M - ·) hsub
  rw [sub_sub_cancel] at hf
  rw [← he]
  constructor
  · rw [hf]
    exact h₁.sub (h₂.sub h₁)
  · unfold regularFlagOrbital flagOrbitalTerm
    rw [hf]
    simp only [Pi.sub_apply,integral_sub h₁ (h₂.sub' h₁),integral_sub h₂ h₁]

set_option maxHeartbeats 1100000 in
theorem integrable_regularNormOne (f : tests F G) : Integrable (φ ω f.val) M.orbital := by
  rcases D.regularSlope_dichotomy b hθ hb s M with ⟨he,_⟩ | ⟨_,hc⟩
  · exact (D.regular_elliptic_term b hθ hb hω hΓ hZ s he M f).2.1
  have hi (p) := (D.integrated_regularNormOne b hθ hb s M hω hΓ hZ f p).1
  have hsub := (hi (0 + D.rankOneUnit b)).sub (hi 0)
  rw [D.flagOrbitalFunction_sub b hθ hb s M hω hΓ,D.orbitWeight_rankOneUnit,
    Complex.ofReal_one,mul_one] at hsub
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
    (show (c₁ : ℂ) ≠ 0 by exact_mod_cast hc.ne')) _).mp hsub

set_option maxHeartbeats 1100000 in
theorem regularLinearTerm_normOne (f : tests F G) :
    D.regularLinearTerm b hθ hb s hω hΓ hZ f = (c₁ : ℂ) * ∫ q, φ ω f.val q ∂M.orbital := by
  obtain ⟨hi,hp⟩ := D.integrated_regularNormOne b hθ hb s M hω hΓ hZ f 0
  obtain ⟨hi',hp'⟩ := D.integrated_regularNormOne b hθ hb s M hω hΓ hZ f (0 + D.rankOneUnit b)
  rw [regularLinearTerm,LinearMap.sub_apply,integralFunctional_apply,integralFunctional_apply,
    ← zero_add (D.rankOneUnit b),hp',hp,regularFlagOrbital,regularFlagOrbital,
    flagOrbitalTerm,flagOrbitalTerm,← integral_sub hi' hi]
  change (∫ q, (orb (0 + D.rankOneUnit b) (δ) ω f.val M - orb 0 (δ) ω f.val M) q ∂M.orbital) = _
  rw [D.flagOrbitalFunction_sub b hθ hb s M hω hΓ,D.orbitWeight_rankOneUnit,
    Complex.ofReal_one,mul_one,integral_const_mul]

end Langlands.TraceFormula.Ordinary.Truncation.Data
