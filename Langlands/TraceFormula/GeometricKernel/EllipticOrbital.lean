import Langlands.TraceFormula.GeometricKernel.CharacterDescent
import Langlands.TraceFormula.GeometricKernel.EllipticFibre
import Langlands.TraceFormula.GeometricKernel.EllipticExpansion

/-! # Elliptic geometric expansion over norm-one centralizers -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ENNReal

namespace Langlands.TraceFormula

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints RestrictionSplitCentre
  ArthurTruncation TwistedParabolic GeometricKernel GeometricKernel.Adelic QuotientIntegration
  BaseChange

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "Γ₁" => rationalNormOneSubgroup F G
local notation "mH" => (Measure.haar : Measure (H))

namespace GeometricKernel.Adelic

/-- Compatible measures for a norm-one orbital term, including the rational covolume. -/
abbrev OrbitalMeasures (θ : G ≅ G) (d : Γ) :=
  TwistedGeometricMeasures (Γ₁) (normOneTwist θ) (normOnePoint d) (mH)

variable (hG : IsConnectedReductive G) (θ : G ≅ G) (d : AdelicGroupPoints.rationalSubgroup F G)
  (ω : AdelicGroupPoints F G →* Circle) (f : AdelicGroupPoints F G → ℂ)

local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint d)
local notation "Λ" => rationalStabilizer θ d.val
local notation "Δ" => Subgroup.subgroupOf (Γ₁) (C)

/-- The integrand on the full twisted centralizer quotient in the norm-one group,
with the vanishing convention for nontrivial restriction of the character. -/
def ellipticOrbitalFunction : LeftQuotient (C) → ℂ :=
  characterDescent (C) (fun c => (ω c.val.val : ℂ))
    (fun x => orbitSummand hG θ ω f d.val x.val)

private theorem orbitSummand_mul (c : C) (x : H) :
    orbitSummand hG θ ω f d.val (c.val * x).val =
      (ω c.val.val : ℂ) * orbitSummand hG θ ω f d.val x.val := by
  have hc := (mem_normOneCentralizer θ d c.val).mp c.property
  have ht := twistedConj_left_mul (adelicPointsIso F θ) d.val ⟨c.val.val,hc⟩ x.val
  simp only [orbitSummand,Subgroup.coe_mul,ht,map_mul ω,Circle.coe_mul,mul_assoc]

theorem ellipticOrbitalFunction_mk (x : H) :
    ellipticOrbitalFunction hG θ d ω f (leftQuotientMap (C) x) =
      if ∀ c : C, ω c.val.val = 1 then orbitSummand hG θ ω f d.val x.val else 0 := by
  unfold ellipticOrbitalFunction
  rw [characterDescent_mk (u := fun x : H => orbitSummand hG θ ω f d.val x.val)
    (χ := fun c : C => (ω c.val.val : ℂ)) (orbitSummand_mul hG θ d ω f)]
  simp only [Circle.coe_eq_one]

theorem ellipticOrbitalFunction_one :
    ellipticOrbitalFunction hG θ d 1 f = twistedOrbitFunction (normOneTwist θ) (normOnePoint d)
      (fun x => average hG f x.val) := by
  funext q
  obtain ⟨x,rfl⟩ := (leftQuotient_isOpenQuotientMap (C)).surjective q
  have h : ∀ c : C, (1 : A →* Circle) c.val.val = 1 := fun _ => rfl
  rw [ellipticOrbitalFunction_mk,ite_eq_left h]
  simp only [orbitSummand,MonoidHom.one_apply,Circle.coe_one,one_mul]
  rfl

attribute [local instance] leftQuotient_borelSpace

/-- The product of the rational centralizer covolume and the character-weighted
orbital integral, in the normalization of the norm-one Haar measure. -/
def ellipticOrbitalTerm (M : OrbitalMeasures θ d) : ℂ :=
  ((M.rational Set.univ).toReal : ℂ) * ∫ p, ellipticOrbitalFunction hG θ d ω f p ∂M.orbital

theorem ellipticOrbitalTerm_one (M : OrbitalMeasures θ d) :
    ellipticOrbitalTerm hG θ d 1 f M = M.term (fun x => average hG f x.val) := by
  rw [ellipticOrbitalTerm,ellipticOrbitalFunction_one]
  rfl

theorem ellipticOrbitalTerm_eq_zero (M : OrbitalMeasures θ d) (c : C) (hc : ω c.val.val ≠ 1) :
    ellipticOrbitalTerm hG θ d ω f M = 0 := by
  have he : ellipticOrbitalFunction hG θ d ω f = fun _ => 0 := by
    funext q
    obtain ⟨x,rfl⟩ := (leftQuotient_isOpenQuotientMap (C)).surjective q
    rw [ellipticOrbitalFunction_mk,ite_eq_right (fun h => hc (h c))]
  rw [ellipticOrbitalTerm,he,integral_zero,mul_zero]

set_option maxHeartbeats 1200000 in
/-- Disintegrate a convergent rational orbit integral for every compatible pair of
quotient measures. -/
theorem rationalOrbitIntegral_eq_orbital (hp : IsProperMap (rationalOrbitMap θ d.val))
    (M : OrbitalMeasures θ d) (hω : Continuous ω) (hωΓ : ∀ a ∈ Γ, ω a = 1)
    {Ω : Set A} (hΩ : IsCompact Ω) (hf : Continuous f) (hsupp : Function.support f ⊆ Ω)
    (hi : Integrable (fun q : LeftCosetSpace (Λ) => orbitSummand hG θ ω f d.val q.out.val)
      (rationalOrbitMeasure θ d.val)) :
    Integrable (ellipticOrbitalFunction hG θ d ω f) M.orbital ∧
      rationalOrbitIntegral hG θ ω f d.val = ellipticOrbitalTerm hG θ d ω f M := by
  let : (mH).IsMulRightInvariant := normOneHaarRightInvariant F G hG.smooth hG.connectedSpace
  have hΛ := isDiscrete_rationalStabilizer θ d.val
  let := LeftCosetSpace.discreteQuotientBorelSpace (Λ) hΛ
  have hν := LeftCosetSpace.haarQuotientMeasure_isCompatible (Λ) hΛ
  let := M.rightInvariant
  let := M.finiteOnCompacts
  let : MeasurableSpace (LeftQuotient (C)) := leftQuotientMeasurableSpace (C)
  let : MeasurableSpace (LeftQuotient (Δ)) := leftQuotientMeasurableSpace (Δ)
  exact integral_characterDescent hΛ (isClosed_twistedCentralizer _ (continuous_normOneTwist θ) _)
    (rationalStabilizer_le θ d) (rationalStabilizer_subgroupOf θ d) hν M.orbital_compatible
    M.rational_compatible (finite_covolume_of_proper θ d hp M)
    (fun c => (ω c.val.val : ℂ)) (fun x => orbitSummand hG θ ω f d.val x.val)
    ((continuous_orbitSummand hG θ d.val hω hf hΩ hsupp).comp continuous_subtype_val)
    (orbitSummand_mul hG θ d ω f) (orbitSummand_invariant hG hωΓ f) hi

end GeometricKernel.Adelic

namespace Ordinary.Truncation.Data

variable [IsAffineHom G.X.hom] (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports) {s : Set (AdelicGroupPoints F G)}
  {ω : AdelicGroupPoints F G →* Circle}
  (hω : Continuous ω) (hωΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  (hωZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
  (hs : s = Set.univ ∨ ∃ O : Classes θ, s = O.val) (he : D.IsEllipticSelection b s)

attribute [local instance] Data.mono

include hθ hb hω hωΓ hωZ hs he in
set_option maxHeartbeats 1500000 in
/-- One finite elliptic expansion for every choice of compatible measures, all
tests in the support bound and all truncation parameters. -/
theorem elliptic_orbital_expansion (Ω : Set A) (hΩ : IsCompact Ω) :
    ∃ R : OrbitRepresentatives θ s Ω,
      (∀ j, Nonempty (OrbitalMeasures θ (R.rep j))) ∧
      ∀ (M : ∀ j, OrbitalMeasures θ (R.rep j)) (f : tests F G), Function.support f.val ⊆ Ω →
        (∀ j, (M j).rational Set.univ ≠ ⊤ ∧
          Integrable (ellipticOrbitalFunction D.reductive θ (R.rep j) ω f.val) (M j).orbital) ∧
        ∀ t, D.integralFunctional b hθ hb hω hωΓ hωZ hs t f =
          ∑ j, ellipticOrbitalTerm D.reductive θ (R.rep j) ω f.val (M j) := by
  obtain ⟨R,hR⟩ := D.elliptic_expansion b hθ hb hω hωΓ hωZ hs he Ω hΩ
  have hp (j) := D.proper_elliptic_orbit b hθ hb hs he (R.rep j) (R.selected j)
  refine ⟨R,fun j => measures_of_proper θ (R.rep j) D.reductive (hp j),fun M f hf => ?_⟩
  obtain ⟨hi,ht⟩ := hR f hf
  have heq (j) := rationalOrbitIntegral_eq_orbital D.reductive θ (R.rep j) ω f.val (hp j)
    (M j) hω hωΓ hΩ f.property.1.1 hf (hi j)
  refine ⟨fun j => ⟨finite_covolume_of_proper θ (R.rep j) (hp j) (M j),(heq j).1⟩, fun t => ?_⟩
  rw [ht,OrbitRepresentatives.orbitSum]
  exact Finset.sum_congr rfl fun j _ => (heq j).2

end Ordinary.Truncation.Data
end Langlands.TraceFormula
