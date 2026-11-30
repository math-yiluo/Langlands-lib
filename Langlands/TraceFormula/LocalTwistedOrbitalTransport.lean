import Langlands.BaseChange.TwistedOrbitalEquiv
import Langlands.TraceFormula.NormOneTwistedOrbitalReplaceFactor

/-! # Transport of nonzero local twisted orbital integrals -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.BaseChange

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v

variable (K : Type u) [Field K] [NumberField K]
  (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]
  (p : FinitePlace K) (a : Aut G)

set_option hygiene false in
local notation "M" => PlaceGroupPoints K G (.inr p)

set_option hygiene false in
local notation "θp" => G.affinePointsTarget a.asIso.hom (placeCompletion K (.inr p))

variable [MeasurableSpace M] [BorelSpace M]
  {Y : Type v} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  [MeasurableSpace Y] [BorelSpace Y]

set_option maxHeartbeats 1800000 in
/-- An intertwining group isomorphism carries compatible measures and local orbital
nonvanishing to the finite-place group. -/
theorem localTwistedOrbitalNonvanishingAt_of_equiv
    (b : M ≃ₜ* Y) (τ : Y →* Y) (hb : ∀ x, b (θp x) = τ (b x))
    (x : M) (f : Y → ℂ)
    (μY : Measure Y) [μY.IsHaarMeasure]
    (μC : Measure (twistedCentralizer τ (b x))) [hHaarC : μC.IsHaarMeasure]
    [hRightC : μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer τ (b x))))
    (hν : IsCompatible _ μY μC ν) (hO : twistedOrbitalIntegral τ (b x) ν f ≠ 0) :
    LocalTwistedOrbitalNonvanishingAt K G p a x (f ∘ b) := by
  have hb' (y : Y) : b.symm (τ y) = θp (b.symm y) := by
    apply b.injective
    rw [b.apply_symm_apply, hb, b.apply_symm_apply]
  let c := twistedCentralizerEquiv b.symm τ θp hb' (b x)
  have hμ' : (μY.map b.symm).IsHaarMeasure := b.symm.isHaarMeasure_map μY
  have hμC' : (μC.map c).IsHaarMeasure := c.isHaarMeasure_map μC
  have hR' : (μC.map c).IsMulRightInvariant := isMulRightInvariant_map c μC
  have hν' := isCompatible_map_twistedOrbit b.symm τ θp hb' (b x) μY μC ν hν
  have hOrb :=
    (integrable_and_twistedOrbitalIntegral_map_equiv b.symm τ θp hb' (b x) ν (f ∘ b)).2
  have hf : (f ∘ b) ∘ b.symm = f := by
    funext y
    simp only [Function.comp_apply, b.apply_symm_apply]
  have h : LocalTwistedOrbitalNonvanishingAt K G p a (b.symm (b x)) (f ∘ b) := by
    refine ⟨μY.map b.symm, hμ', μC.map c, hR', inferInstance, inferInstance, _, hν', ?_⟩
    rwa [hOrb, hf]
  simpa only [b.symm_apply_apply] using h

end Langlands.TraceFormula
