import Langlands.TraceFormula.AdelicFinitePlaceExterior
import Langlands.TraceFormula.NormOneFinitePlaceCalibratedTrace

/-! # Local orbital equality from two factorized adelic trace identities -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.BaseChange
open AdelicGroupAutomorphism

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

variable (K : Type u) [Field K] [NumberField K]
  (G W : GroupScheme (Spec (CommRingCat.of K)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine W.X.left] [LocallyOfFiniteType W.X.hom]
  (v : FinitePlace K)
  (T : CommGroupScheme (Spec (CommRingCat.of K)))
  (iG : T.toGrp ⟶ G) (hiG : Function.Injective (characterRestrict iG))
  [(characterRestrict iG).range.FiniteIndex]
  (iW : T.toGrp ⟶ W) (hiW : Function.Injective (characterRestrict iW))
  [(characterRestrict iW).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
  (hcG : IsCentral iG) (hcW : IsCentral iW)

local notation "HG" => normOneSubgroup K G
local notation "HW" => normOneSubgroup K W
local notation "MG" => PlaceGroupPoints K G (Sum.inr v)
local notation "MW" => PlaceGroupPoints K W (Sum.inr v)

set_option maxRecDepth 4000 in
local instance : DecidableEq (Place K) := Classical.decEq _

set_option maxRecDepth 4000 in
/-- Calibrating two adelic trace identities whose tensors differ only at a
specified finite place gives equality of the selected local orbital integrals. -/
def CalibratedAdelicTensorTraceStatement : Prop :=
  let μHG : Measure HG := Measure.haar
  let μHW : Measure HW := Measure.haar
  let RG := rationalNormOneSubgroup K G
  let RW := rationalNormOneSubgroup K W
  let DG := normOneFinitePlaceDecomposition K G v T iG hiG I e hcG
  let DW := normOneFinitePlaceDecomposition K W v T iW hiW I e hcW
  ∀ [MeasurableSpace MG] [BorelSpace MG] [MeasurableSpace MW] [BorelSpace MW]
    [μHG.IsMulRightInvariant] [μHW.IsMulRightInvariant]
    (aG : Aut G) (aW : Aut W),
    iG ≫ aG.asIso.hom = iG → iW ≫ aW.asIso.hom = iW →
    ∀ (rG : RG) (rW : RW),
    let θG := (normOneAut K aG).toMonoidHom
    let θW := (normOneAut K aW).toMonoidHom
    let θvG := G.affinePointsTarget aG.asIso.hom (placeCompletion K (.inr v))
    let θvW := W.affinePointsTarget aW.asIso.hom (placeCompletion K (.inr v))
    let CvG := twistedCentralizer θvG (DG.symm (rG : HG)).1
    let CvW := twistedCentralizer θvW (DW.symm (rW : HW)).1
    (∀ x y : twistedCentralizer θG (rG : HG), x * y = y * x) →
    (∀ x y : twistedCentralizer θW (rW : HW), x * y = y * x) →
    ∀ (μvG : Measure MG) [μvG.IsHaarMeasure] (μvW : Measure MW) [μvW.IsHaarMeasure]
    (μCvG : Measure CvG) [μCvG.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μCvG]
    [μCvG.IsOpenPosMeasure] (μCvW : Measure CvW) [μCvW.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μCvW] [μCvW.IsOpenPosMeasure]
    (νvG : Measure (LeftQuotient CvG)) (νvW : Measure (LeftQuotient CvW)),
    IsCompatible CvG μvG μCvG νvG → IsCompatible CvW μvW μCvW νvW →
    ∀ (S : Finset (Place K)), (Sum.inr v : Place K) ∈ S →
    ∀ (UG : (i : Place K) → Subgroup (PlaceGroupPoints K G i))
      (UW : (i : Place K) → Subgroup (PlaceGroupPoints K W i))
      (fG : Bool → AdelicGroupPoints K G → ℂ) (fW : Bool → AdelicGroupPoints K W → ℂ)
      (locG : Bool → (i : Place K) → PlaceGroupPoints K G i → ℂ)
      (locW : Bool → (i : Place K) → PlaceGroupPoints K W i → ℂ),
    (∀ j, IsAdelicFactorization K S (locG j) UG (fG j)) →
    (∀ j, IsAdelicFactorization K S (locW j) UW (fW j)) →
    (∀ i ∈ S.erase (.inr v), locG true i = locG false i) →
    (∀ i ∈ S.erase (.inr v), locW true i = locW false i) →
    let ρG := normalizedPositiveHaarMeasure K G T iG hiG I e hcG
    let ρW := normalizedPositiveHaarMeasure K W T iW hiW I e hcW
    let F₁ (j : Bool) := normOnePositiveAverage K G T iG ρG (fG j)
    let F₂ (j : Bool) := normOnePositiveAverage K W T iW ρW (fW j)
    let OG (j : Bool) := twistedOrbitalIntegral θvG (DG.symm (rG : HG)).1 νvG (locG j (.inr v))
    let OW (j : Bool) := twistedOrbitalIntegral θvW (DW.symm (rW : HW)).1 νvW (locW j (.inr v))
    ∀ (traceG traceW : Bool → ℂ) (c : ℂ), c ≠ 0 →
    (∀ (j : Bool) (d : TwistedGeometricMeasures RG θG (rG : HG) μHG),
      traceG j = d.term (F₁ j)) →
    (∀ (j : Bool) (d : TwistedGeometricMeasures RW θW (rW : HW) μHW),
      traceW j = d.term (F₂ j)) →
    (∀ j, traceW j = c * traceG j) → traceG false ≠ 0 → OW false = OG false → OW true = OG true

set_option maxRecDepth 4200 in
set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem calibratedAdelicTensorTrace :
    CalibratedAdelicTensorTraceStatement K G W v T iG hiG iW hiW I e hcG hcW := by
  unfold CalibratedAdelicTensorTraceStatement
  intro μHG μHW RG RW DG DW _ _ _ _ _ _ aG aW haG haW rG rW θG θW θvG θvW CvG CvW
    hCommG hCommW μvG _ μvW _ μCvG _ _ _ μCvW _ _ _ νvG νvW hνG hνW
    S hv UG UW fG fW locG locW hFactG hFactW hLocG hLocW ρG ρW F₁ F₂ OG OW
    traceG traceW c hc hTraceG hTraceW hTrace hNonzeroTrace hCal
  let exteriorG := finitePlaceExteriorFactor K G v S UG (locG false)
  let exteriorW := finitePlaceExteriorFactor K W v S UW (locW false)
  obtain ⟨hInsG, hSepG⟩ := adelicFinitePlaceExterior K G v S UG (locG false) hv
  obtain ⟨hInsW, hSepW⟩ := adelicFinitePlaceExterior K W v S UW (locW false) hv
  have hsG (j : Bool) : fG j = fun z => locG j (.inr v) (atPlace K G (.inr v) z) * exteriorG z :=
    hSepG (fG j) (locG j) (hFactG j) (by cases j <;> first | exact fun _ _ => rfl | exact hLocG)
  have hsW (j : Bool) : fW j = fun z => locW j (.inr v) (atPlace K W (.inr v) z) * exteriorW z :=
    hSepW (fW j) (locW j) (hFactW j) (by cases j <;> first | exact fun _ _ => rfl | exact hLocW)
  have h := normOneFinitePlaceCalibratedTrace K G W v T iG hiG iW hiW I e hcG hcW
  refine h aG aW haG haW rG rW hCommG hCommW μvG μvW μCvG μCvW νvG νvW hνG hνW
    exteriorG exteriorW hInsG hInsW (fun j => locG j (.inr v)) (fun j => locW j (.inr v))
    traceG traceW c hc ?_ ?_ hTrace hNonzeroTrace hCal
  · intro j d
    have hEq := hTraceG j d
    dsimp only [F₁] at hEq
    rw [hsG j] at hEq
    exact hEq
  · intro j d
    have hEq := hTraceW j d
    dsimp only [F₂] at hEq
    rw [hsW j] at hEq
    exact hEq

end Langlands.TraceFormula
