import Langlands.Stabilization.TwistedElliptic.TraceDensityPlacewise
import Langlands.Stabilization.TwistedElliptic.InnerTransportReductionProof
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Haar measures of finite boxes in adelic subgroups -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global Adelic AdelicGroupPoints

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]
  {H : GroupScheme (Spec (CommRingCat.of F))}
  {S : Subgroup (AdelicGroupPoints F H)}
  {T : ∀ p : Place F, Subgroup (PlaceGroupPoints F H p)}

theorem isClosed_atOnly [IsAffine H.X.left]
    (hS : IsClosed (S : Set (AdelicGroupPoints F H))) (p : Place F) :
    IsClosed (atOnly S p : Set (AdelicGroupPoints F H)) := by
  have heq : (atOnly S p : Set (AdelicGroupPoints F H)) =
      (S : Set _) ∩ ⋂ q, ⋂ _ : q ≠ p, (atPlace F H q) ⁻¹' {1} := by
    ext
    simp [atOnly]
  rw [heq]
  exact hS.inter (isClosed_iInter fun q => isClosed_iInter fun _ =>
    isClosed_singleton.preimage (atPlace F H q).continuous)

/-- Real mass on a one-place subgroup of a set in the ambient group. -/
def sliceMass (dm : ∀ p, Measure (atOnly S p)) (p : Place F) (A : Set (AdelicGroupPoints F H)) : ℝ :=
  (dm p (Subtype.val ⁻¹' A)).toReal

theorem mass_pos_of_compact_nhds {B : Type*} [TopologicalSpace B] [MeasurableSpace B]
    (m : Measure B) [Measure.IsOpenPosMeasure m] [IsFiniteMeasureOnCompacts m]
    {C : Set B} {x : B} (hc : IsCompact C) (hC : C ∈ 𝓝 x) : 0 < (m C).toReal :=
  ENNReal.toReal_pos (m.measure_pos_of_mem_nhds hC).ne' hc.measure_lt_top.ne

variable [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]

theorem exists_slice_haar (hS : IsClosed (S : Set (AdelicGroupPoints F H))) :
    ∃ dm : ∀ p, Measure (atOnly S p), ∀ p, (dm p).IsHaarMeasure := by
  have : ∀ p, LocallyCompactSpace (atOnly S p) := fun p => (isClosed_atOnly hS p).locallyCompactSpace
  exact ⟨fun _ => Measure.haar, fun _ => inferInstance⟩

/-- The outside Haar measure absorbs the entire normalization of the
product relative to the prescribed one-place measures. -/
theorem IsPlacewise.exists_box_measure (h : IsPlacewise S T)
    (hS : IsClosed (S : Set (AdelicGroupPoints F H))) (s : Finset (Place F))
    (m : Measure S) [m.IsHaarMeasure] (dm : ∀ p, Measure (atOnly S p))
    [∀ p, (dm p).IsHaarMeasure] :
    ∃ ν : Measure (outside S s), ν.IsHaarMeasure ∧
      ∀ (C : Set (outside S s)) (U : Place F → ℝ → Set (AdelicGroupPoints F H)) (r : ℝ),
        (∀ p ∈ s, U p r ⊆ atOnly S p) →
        ((m.map Subtype.val) (box s (Subtype.val '' C) U r)).toReal =
          (ν C).toReal * ∏ p ∈ s, sliceMass dm p (U p r) := by
  classical
  have := AdelicGroupPoints.secondCountableTopology F H
  have : ∀ p, SecondCountableTopology (atOnly S p) := fun p =>
    (isClosed_atOnly hS p).isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  have : ∀ p, LocallyCompactSpace (atOnly S p) := fun p => (isClosed_atOnly hS p).locallyCompactSpace
  have : SecondCountableTopology (outside S s) :=
    (isClosed_outside hS s).isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  have : LocallyCompactSpace (outside S s) := (isClosed_outside hS s).locallyCompactSpace
  let ν : Measure (outside S s) := Measure.haar
  let P := (Measure.pi fun i : s => dm i.val).prod ν
  let e := h.split s
  let b := Measure.haarScalarFactor (m.map e.symm) P
  have hb : 0 < b := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  have heq : m.map e.symm = b • P := Measure.isMulLeftInvariant_eq_smul _ _
  refine ⟨b • ν, Measure.IsHaarMeasure.nnreal_smul ν hb.ne', ?_⟩
  intro C U r hU
  have hi : MeasurableEmbedding (Subtype.val : S → AdelicGroupPoints F H) :=
    MeasurableEmbedding.subtype_coe hS.measurableSet
  have he : MeasurableEmbedding e.symm := e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have him (A) : h.split s '' A = e.symm ⁻¹' A := e.toEquiv.image_eq_preimage_symm A
  rw [hi.map_apply, h.preimage_box s C U r hU, him,
    ← he.map_apply, heq, Measure.smul_apply, Measure.smul_apply, ENNReal.toReal_smul,
    ENNReal.toReal_smul, NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul]
  unfold P
  rw [Measure.prod_prod, Measure.pi_pi, ENNReal.toReal_mul, ENNReal.toReal_prod,
    ← Finset.prod_attach s (fun p => sliceMass dm p (U p r))]
  change (b : ℝ) * ((∏ i : s, sliceMass dm i.val (U i.val r)) * (ν C).toReal) =
    ((b : ℝ) * (ν C).toReal) * ∏ i : s, sliceMass dm i.val (U i.val r)
  ring

end Langlands.Stabilization.TwistedElliptic.TraceDensity
