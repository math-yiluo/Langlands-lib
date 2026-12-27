import Langlands.TraceFormula.Ordinary.CentralTorusDatum
import Langlands.TraceFormula.Ordinary.TermProjection

/-! # Intrinsic torus coordinates for the central trace average -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary

theorem TraceTerm.trace_principal {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (P : TraceTerm.{0,0} H) (s : Set (UnitaryClass.{0,0} H))
    (dg : Measure H) [dg.IsHaarMeasure] (g : C_c(H, ℂ))
    {Z : Subgroup H} (Γ : Subgroup Z) (hZ : Z ≤ Subgroup.center H)
    (hΓ : ∀ r : Γ, ∀ x, P.ρ r.val.val x = x) (r : Γ) (z : Z) :
    P.trace s dg (CentralLift.translate (r.val * z) g) =
      P.trace s dg (CentralLift.translate z g) := by
  suffices he : P.operator dg (CentralLift.translate (r.val * z) g) =
      P.operator dg (CentralLift.translate z g) by
    rw [trace, trace, compression, compression, he]
  ext1 x
  change (∫ h : H, g ((r.val.val * z.val) * h) • P.ρ h (P.U x) ∂dg) =
    ∫ h : H, g (z.val * h) • P.ρ h (P.U x) ∂dg
  rw [← integral_mul_left_eq_self («μ» := dg) (fun h => g (z.val * h) • P.ρ h (P.U x))
    r.val.val]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  change g ((r.val.val * z.val) * h) • P.ρ h (P.U x) =
    g (z.val * (r.val.val * h)) • P.ρ (r.val.val * h) (P.U x)
  rw [← mul_assoc, Subgroup.mem_center_iff.mp (hZ r.val.property) z.val, map_mul P.ρ]
  exact congrArg (g (r.val.val * z.val * h) • ·) (hΓ r (P.ρ h (P.U x))).symm

namespace CentralTorus

open CentralFibre

variable {F : Type} [Field F] [NumberField F]
    {G T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom]

local notation "Γ₀" => rationalNormOneSubgroup F T

/-- The intrinsic quotient measure of the norm-one group of the torus
divided by its total mass. -/
def probability (F : Type) [Field F] [NumberField F]
    (T : GroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] :
    Measure (NormOneRationalQuotient F T) :=
  (normOneRationalQuotientHaarMeasure F T Set.univ)⁻¹ • normOneRationalQuotientHaarMeasure F T

theorem probability_prob (hT : IsTorus T) : IsProbabilityMeasure (probability F T) where
  measure_univ := by
    have := (hasCompactNormOneRationalCover_of_isTorus F T hT).compactSpace
    have hred := hT.isConnectedReductive_of_fieldSplitting
    have := normOneHaarRightInvariant F T hred.smooth hred.connectedSpace
    rw [probability, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.mpr
      (normOneRationalQuotientHaarMeasure_isCompatible F T).nonzero) isCompact_univ.measure_lt_top.ne

variable [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (j : T ⟶ G) [IsClosedImmersion j.hom.hom.left] (hT : IsTorus T) (hj : IsCentral j)
    (D : TestCompacts F G) (ζ : AdelicGroupPoints F T →* Circle) (hζ : Continuous ζ)
    (dz : Measure (normOneSubgroup F T)) [dz.IsHaarMeasure]

local notation "A₀" => datum j hT hj D ζ hζ dz
local notation "v" => kernelEquiv j hT hj
local notation "Q" => LeftQuotient (CentralDatum.principal A₀)

/-- The actual principal quotients are homeomorphic, by the rational
point criterion for closed immersions. -/
def quotientEquiv : NormOneRationalQuotient F T ≃ₜ Q :=
  Homeomorph.Quotient.congr (v).toHomeomorph (by
    intro x y
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change y * x⁻¹ ∈ Γ₀ ↔ v y * (v x)⁻¹ ∈ (A₀).principal
    rw [← map_inv, ← map_mul]
    exact (principal_iff j _).symm)

local notation "E" => quotientEquiv j hT hj D ζ hζ dz

theorem quotientEquiv_mk (x : normOneSubgroup F T) :
    E (Quotient.mk _ x) = Quotient.mk _ (v x) := rfl

variable [MeasurableSpace (LeftQuotient (datum j hT hj D ζ hζ dz).principal)]
    [BorelSpace (LeftQuotient (datum j hT hj D ζ hζ dz).principal)]

theorem quotient_measure :
    MeasurePreserving E (probability F T) (A₀).principalProbability := by
  have hm := probability_prob (F := F) hT
  have hred := hT.isConnectedReductive_of_fieldSplitting
  have := normOneHaarRightInvariant F T hred.smooth hred.connectedSpace
  have hr (z : normOneSubgroup F T) :
      MeasurePreserving (rightTranslate Γ₀ z) (probability F T) (probability F T) := by
    have h := (normOneRationalQuotientHaarMeasure_isCompatible F T).right_invariant z
    refine ⟨h.measurable, ?_⟩
    rw [probability, Measure.map_smul _ h.measurable.aemeasurable, h.map_eq]
  have : IsProbabilityMeasure ((probability F T).map E) :=
    (Measure.isProbabilityMeasure_map_iff (E).continuous.measurable.aemeasurable).mpr hm
  have : (probability F T).Regular := by
    unfold probability
    infer_instance
  have : ((probability F T).map E).Regular := Measure.Regular.map E
  refine ⟨(E).continuous.measurable, (A₀).principalProbability_unique _ ?_⟩
  intro w
  obtain ⟨z, rfl⟩ := (v).surjective w
  refine ⟨(rightTranslate _ _).continuous.measurable, ?_⟩
  have hc : (rightTranslate (A₀).principal (v z)) ∘ E = E ∘ (rightTranslate Γ₀ z) := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change Quotient.mk _ (v x * v z) = Quotient.mk _ (v (x * z))
      rw [map_mul]
  erw [Measure.map_map (rightTranslate (A₀).principal (v z)).continuous.measurable
      (E).continuous.measurable,
    hc, ← Measure.map_map (E).continuous.measurable (hr z).measurable, (hr z).map_eq]

variable (ha : ∀ q, ζ (rational F T q) = 1)

include ha in
/-- Evaluate a central average on the intrinsic principal quotient of
the torus with the original automorphic character. -/
theorem average (J : kernel (A₀).Z → ℂ)
    (hJ : ∀ r : (A₀).principal, ∀ z, J (r.val * z) = J z) :
    CentralProjection.average (A₀).principal (A₀).principalProbability (A₀).onKernel J =
      ∫ q : NormOneRationalQuotient F T, J (v q.out) * (ζ q.out.val : ℂ) ∂probability F T := by
  let d := descend (A₀).principal J hJ
  have he (z : kernel (A₀).Z) : J (leftQuotientMap (A₀).principal z).out = J z := by
    change d (Quotient.mk _ (leftQuotientMap (A₀).principal z).out) =
      d (leftQuotientMap (A₀).principal z)
    rw [Quotient.out_eq]
  unfold CentralProjection.average
  rw [← (quotient_measure j hT hj D ζ hζ dz).integral_comp (E).measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  have hq : E q = leftQuotientMap (A₀).principal (v q.out) :=
    congrArg E (Quotient.out_eq q).symm
  change J (E q).out * ((A₀).onKernel (E q).out : ℂ) = _
  erw [hq, he, CentralProjection.out_mk _ _ (automorphic j hT hj D ζ hζ dz ha), datum_onKernel]

include ha in
/-- For every term on which the central principal points act trivially,
the projected trace is the intrinsic torus integral. -/
theorem projected (P : TraceTerm.{0,0} (normOneSubgroup F G))
    (s : Set (UnitaryClass.{0,0} (normOneSubgroup F G)))
    (dg : Measure (normOneSubgroup F G)) [dg.IsHaarMeasure]
    (g : C_c(normOneSubgroup F G, ℂ))
    (hp : ∀ r : (A₀).principal, ∀ x, P.ρ r.val.val x = x) :
    P.projected s (A₀).principal (A₀).onKernel dg g (A₀).principalProbability =
      ∫ q : NormOneRationalQuotient F T,
        P.trace s dg (CentralLift.translate (v q.out) g) *
          (ζ q.out.val : ℂ) ∂probability F T :=
  average j hT hj D ζ hζ dz ha (fun z => P.trace s dg (CentralLift.translate z g))
    (P.trace_principal s dg g (A₀).principal (A₀).central_kernel hp)

end CentralTorus
end Langlands.TraceFormula.Ordinary
