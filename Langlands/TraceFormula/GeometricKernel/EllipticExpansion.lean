import Langlands.TraceFormula.GeometricKernel.EllipticCentralizer

/-! # Integrated elliptic expansion on the norm-one quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Pointwise ENNReal

namespace Langlands.TraceFormula

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints RestrictionSplitCentre
  ArthurTruncation TwistedParabolic GeometricKernel GeometricKernel.Adelic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {θ : G ≅ G} {ω : AdelicGroupPoints F G →* Circle} {s Ω : Set (AdelicGroupPoints F G)}

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "Γ₁" => rationalNormOneSubgroup F G
local notation "B₀" => LeftCosetSpace.fundamentalDomain (Γ₁) (isDiscrete_rationalNormOneSubgroup F G)
local notation "mH" => (Measure.haar : Measure (H))
local notation "dm₁" => normOneRationalQuotientHaarMeasure F G
local notation "τ" => adelicPointsIso F θ

namespace GeometricKernel.Adelic

variable (hG : IsConnectedReductive G)

/-- The elliptic geometric expression over a list of rational orbit representatives. -/
def OrbitRepresentatives.orbitSum (R : OrbitRepresentatives θ s Ω) (ω : A →* Circle)
    (f : A → ℂ) : ℂ := ∑ j, rationalOrbitIntegral hG θ ω f (R.rep j).val

set_option maxHeartbeats 1200000 in
/-- Unfold one orbit period, including absolute convergence on the fundamental domain. -/
theorem integral_orbitPeriod (hω : Continuous ω) (hωΓ : ∀ a ∈ Γ, ω a = 1)
    {f : A → ℂ} (hf : Continuous f) (hΩ : IsCompact Ω) (hsupp : Function.support f ⊆ Ω)
    (d : A) (hint : Integrable (fun q : LeftCosetSpace (rationalStabilizer θ d) =>
      orbitSummand hG θ ω f d q.out.val) (rationalOrbitMeasure θ d)) :
    (∫⁻ x in B₀, ∑' q : RationalCosets θ d, ‖orbitSummand hG θ ω f d (q.out.val * x.val)‖ₑ ∂mH) ≠ ⊤ ∧
    IntegrableOn (fun x : H => orbitPeriod hG θ ω f d x.val) (B₀) (mH) ∧
    (∫ x in B₀, orbitPeriod hG θ ω f d x.val ∂mH) = rationalOrbitIntegral hG θ ω f d := by
  have : Countable Γ := LeftCosetSpace.countable_of_isDiscrete _ (isDiscrete_rationalSubgroup F G)
  let Λ := rationalStabilizer θ d
  let ρ (q : RationalCosets θ d) : H :=
    ⟨q.out.val,rationalSubgroup_le_normOneSubgroup F G q.out.property⟩
  have hρΓ (q) : ρ q ∈ Γ₁ := (mem_rationalNormOneSubgroup_iff_val _).mpr q.out.property
  have hρ (x : H) (hx : x ∈ Γ₁) : ∃! q, x * (ρ q)⁻¹ ∈ Λ := by
    have hm (q) : x * (ρ q)⁻¹ ∈ Λ ↔ x.val * q.out.val⁻¹ ∈ twistedCentralizer (τ) d :=
      ⟨fun h => h.2,fun h => ⟨(Γ₁).mul_mem hx ((Γ₁).inv_mem (hρΓ q)),h⟩⟩
    exact (existsUnique_congr hm).mpr (RankinSelbergGlobal.Unfolding.existsUnique_cosetRep
      (twistedCentralizer (τ) d) Γ x.val ((mem_rationalNormOneSubgroup_iff_val x).mp hx))
  have hmT := LeftCosetSpace.measurableSet_fundamentalDomain _ (isDiscrete_rationalNormOneSubgroup F G)
  have htT := LeftCosetSpace.fundamentalDomain_unique _ (isDiscrete_rationalNormOneSubgroup F G)
  have hdom : IsFundamentalDomain Λ (⋃ q, ρ q • (B₀)) (mH) :=
    EisensteinConstantTerm.isFundamentalDomain_iUnion_smul
      (show Λ ≤ Γ₁ from inf_le_left) hmT htT ρ hρΓ hρ (mH)
  have hν : rationalOrbitMeasure θ d = LeftCosetSpace.quotientMeasure Λ (mH) (⋃ q, ρ q • (B₀)) :=
    LeftCosetSpace.discreteQuotientMeasure_eq _ (isDiscrete_rationalStabilizer θ d) _ hdom
  let u (x : H) := orbitSummand hG θ ω f d x.val
  have hm : Measurable u := (continuous_orbitSummand hG θ d hω hf hΩ hsupp).measurable.comp
    continuous_subtype_val.measurable
  have hu (a : Λ) (x : H) : u (a.val * x) = u x := orbitSummand_invariant hG hωΓ f a x
  have hfin : (∫⁻ x in B₀, ∑' q, ‖u (ρ q * x)‖ₑ ∂mH) ≠ ⊤ := by
    rw [← EisensteinConstantTerm.lintegral_unfold (mH) hmT htT ρ hρΓ hρ hm hu, ← hν]
    exact hint.hasFiniteIntegral.ne
  obtain ⟨_,hi,he⟩ := EisensteinConstantTerm.integral_unfold (mH) hmT htT ρ hρΓ hρ hm hu hfin
  refine ⟨hfin,hi,?_⟩
  rw [rationalOrbitIntegral,hν]
  exact he.symm

end GeometricKernel.Adelic

namespace Ordinary.Truncation.Data

variable [IsAffineHom G.X.hom] (D : Data F G) (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports)
  (hω : Continuous ω) (hωΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  (hωZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
  (hs : s = Set.univ ∨ ∃ O : Classes θ, s = O.val)
  (he : D.IsEllipticSelection b s)

attribute [local instance] Data.mono

local notation "dm" => canonicalMeasure F G
local notation "Q" => CanonicalQuotient F G
local notation "Q₁" => NormOneRationalQuotient F G

include hθ hb hω hωΓ hωZ hs he

private theorem integrated_fundamental (f : tests F G) (t : V D.torus) :
    D.integrated b ω s f.val t = ∫ x in B₀, classSum D.reductive θ ω s f.val x.val ∂mH := by
  let : BorelSpace Q := canonicalQuotient_borelSpace F G centralSplitTorusCharacter D.reductive
  let e := (canonicalNormOneQuotientHomeomorph F G D.reductive).toMeasurableEquiv
  have hp : MeasurePreserving e dm₁ dm :=
    measurePreserving_canonicalNormOneQuotientHomeomorph F G D.reductive
  let u := quotientClassSum D.reductive θ ω s f.val
  obtain ⟨hi,hi'⟩ := D.integrated_elliptic b hθ hb hω hωΓ hωZ hs he f t
  have hm : AEStronglyMeasurable (fun q => u (e q)) dm₁ :=
    hi.aestronglyMeasurable.comp_measurePreserving hp
  rw [hi',← hp.integral_comp' u]
  refine (LeftCosetSpace.integral_quotientMeasure (Γ₁) (mH) (B₀) _ hm).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hx : e (LeftCosetSpace.mk (Γ₁) x) =
      LeftCosetSpace.mk (canonicalRationalSubgroup F G) x.val := by
    change canonicalNormOneQuotientHomeomorph F G D.reductive (LeftCosetSpace.mk (Γ₁) x) = _
    rw [coe_canonicalNormOneQuotientHomeomorph]
    rfl
  change u (e (LeftCosetSpace.mk (Γ₁) x)) = _
  rw [hx]
  exact D.quotientClassSum_mk b hθ hb hω hωΓ hωZ hs he f x.val

set_option maxHeartbeats 1000000 in
/-- Every list meeting the compact support bound gives the same expansion. -/
theorem integrated_eq_orbitSum (R : OrbitRepresentatives θ s Ω) (hΩ : IsCompact Ω)
    (f : tests F G) (hf : Function.support f.val ⊆ Ω) (t : V D.torus) :
    D.integrated b ω s f.val t = R.orbitSum D.reductive ω f.val := by
  have hstab := (D.coarse_stability b hθ hb hs).2
  obtain ⟨E⟩ := D.ellipticReduction b hθ hb he hstab hΩ
  have hu (j : Fin R.size) := integral_orbitPeriod D.reductive hω hωΓ f.property.1.1 hΩ hf
    (R.rep j).val (E.integrable_orbitSummand D.reductive (R.rep j).property (R.selected j)
      hω hωΓ f.property.1.1 hΩ hf)
  have hpoint (x : H) := R.classSum_eq D.reductive hstab hωΓ hΩ f.property.1.1 hf x.property
  rw [D.integrated_fundamental b hθ hb hω hωΓ hωZ hs he f t]
  simp only [hpoint]
  rw [integral_finsetSum _ (fun j _ => (hu j).2.1)]
  exact Finset.sum_congr rfl fun j _ => (hu j).2.2

/-- Uniform rational orbit expansion for the evaluated elliptic term at all parameters. -/
theorem elliptic_expansion (Ω : Set A) (hΩ : IsCompact Ω) :
    ∃ R : OrbitRepresentatives θ s Ω, ∀ f : tests F G, Function.support f.val ⊆ Ω →
      (∀ j, Integrable (fun q : LeftCosetSpace (rationalStabilizer θ (R.rep j).val) =>
        orbitSummand D.reductive θ ω f.val (R.rep j).val q.out.val)
        (rationalOrbitMeasure θ (R.rep j).val)) ∧
      ∀ t, D.integralFunctional b hθ hb hω hωΓ hωZ hs t f = R.orbitSum D.reductive ω f.val := by
  obtain ⟨E⟩ := D.ellipticReduction b hθ hb he (D.coarse_stability b hθ hb hs).2 hΩ
  obtain ⟨R⟩ := E.representatives
  refine ⟨R,fun f hf => ⟨fun j => E.integrable_orbitSummand D.reductive (R.rep j).property
    (R.selected j) hω hωΓ f.property.1.1 hΩ hf,fun t => ?_⟩⟩
  rw [integralFunctional_apply, D.integrated_eq_orbitSum b hθ hb hω hωΓ hωZ hs he R hΩ f hf t]

end Ordinary.Truncation.Data
end Langlands.TraceFormula
