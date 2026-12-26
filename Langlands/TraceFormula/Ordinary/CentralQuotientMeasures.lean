import Langlands.TraceFormula.Ordinary.DiscreteComponent
import Langlands.TraceFormula.Ordinary.NormalizedHaar
import Langlands.Analysis.Local.OpenImageWeilFibration
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Analysis.Local.QuotientInvariantComparison

/-! # The two quotient measures for ordinary central projection -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary.CentralDatum

open CentralFibre

attribute [local instance] invariant finite

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (A : CentralDatum F G)

local notation "N" => normOneSubgroup F G

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem kernel_closed : IsClosed (kernel A.Z : Set N) :=
  A.closed.preimage continuous_subtype_val

theorem principal_discrete : DiscreteTopology A.principal := by
  let j : A.principal → rationalNormOneSubgroup F G := fun z => ⟨z.val.val, z.property⟩
  exact DiscreteTopology.of_continuous_injective (f := j)
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    (fun _ _ h => Subtype.ext (Subtype.ext
      (congrArg (fun z : rationalNormOneSubgroup F G => z.val) h)))

variable [A.dz.IsHaarMeasure]

section Principal

variable [MeasurableSpace (LeftQuotient A.principal)] [BorelSpace (LeftQuotient A.principal)]

private theorem principal_exists :
    ∃ ν : Measure (LeftQuotient A.principal), IsCompatible A.principal A.dz Measure.count ν := by
  have : LocallyCompactSpace (kernel A.Z) := A.kernel_closed.locallyCompactSpace
  have : SecondCountableTopology (kernel A.Z) :=
    TopologicalSpace.Subtype.secondCountableTopology (kernel A.Z : Set N)
  have := A.principal_discrete
  exact compatibleMeasureExists_counting A.principal A.dz

/-- The central quotient before probability normalization, using counting
measure on the principal points. -/
def principalMeasure : Measure (LeftQuotient A.principal) :=
  (principal_exists A).choose

theorem principalMeasure_compatible :
    IsCompatible A.principal A.dz Measure.count A.principalMeasure :=
  (principal_exists A).choose_spec

/-- Divide the quotient measure by its mass for the character average.
This has mass one when the principal quotient is compact. -/
def principalProbability : Measure (LeftQuotient A.principal) :=
  (A.principalMeasure Set.univ)⁻¹ • A.principalMeasure

theorem principalProbability_right (z : kernel A.Z) :
    MeasurePreserving (rightTranslate A.principal z) A.principalProbability A.principalProbability := by
  have h := A.principalMeasure_compatible.right_invariant z
  refine ⟨h.measurable, ?_⟩
  rw [principalProbability, Measure.map_smul _ h.measurable.aemeasurable, h.map_eq]

instance principalProbability_prob [CompactSpace (LeftQuotient A.principal)] :
    IsProbabilityMeasure A.principalProbability where
  measure_univ := by
    have := A.principalMeasure_compatible.regular
    rw [principalProbability, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.mpr
      A.principalMeasure_compatible.nonzero) (isCompact_univ.measure_lt_top.ne)

theorem principalProbability_unique [CompactSpace (LeftQuotient A.principal)]
    (ν : Measure (LeftQuotient A.principal)) [IsProbabilityMeasure ν] [ν.Regular]
    (hν : ∀ z, MeasurePreserving (rightTranslate A.principal z) ν ν) :
    ν = A.principalProbability := by
  have : LocallyCompactSpace (kernel A.Z) := A.kernel_closed.locallyCompactSpace
  have := A.principal_discrete
  have : SecondCountableTopology (kernel A.Z) :=
    TopologicalSpace.Subtype.secondCountableTopology (kernel A.Z : Set N)
  have : SecondCountableTopology A.principal :=
    TopologicalSpace.Subtype.secondCountableTopology (A.principal : Set (kernel A.Z))
  have : (Measure.count : Measure A.principal).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ hs => Measure.count_apply_lt_top.mpr hs.finite_of_discrete
      open_pos := fun _ _ hs => Measure.count_ne_zero hs }
  have := A.principalMeasure_compatible.regular
  obtain ⟨c, -, hc⟩ := exists_pos_smul_eq_of_rightInvariant_quotient A.principal
    Subgroup.isClosed_of_discreteTopology Measure.count ν A.principalMeasure
    (NeZero.ne ν) A.principalMeasure_compatible.nonzero hν
    A.principalMeasure_compatible.right_invariant
  have hu := congrArg (fun m : Measure (LeftQuotient A.principal) => m Set.univ) hc
  change ν Set.univ = (ENNReal.ofReal c • A.principalMeasure) Set.univ at hu
  rw [measure_univ, Measure.smul_apply, smul_eq_mul] at hu
  have he : ENNReal.ofReal c = (A.principalMeasure Set.univ)⁻¹ := by
    calc
      _ = ENNReal.ofReal c * (A.principalMeasure Set.univ * (A.principalMeasure Set.univ)⁻¹) := by
        rw [ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.mpr
          A.principalMeasure_compatible.nonzero) isCompact_univ.measure_lt_top.ne, mul_one]
      _ = _ := by rw [← mul_assoc, ← hu, one_mul]
  rw [hc, he, principalProbability]

end Principal

section Ambient

variable [MeasurableSpace (LeftQuotient (kernel A.Z))] [BorelSpace (LeftQuotient (kernel A.Z))]
    (hG : IsConnectedReductive G) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (e : RealCharacterDual F G ≃L[ℝ] E)
    [MeasurableSpace E] [BorelSpace E]

private theorem ambient_exists :
    ∃ ν : Measure (LeftQuotient (kernel A.Z)),
      IsCompatible (kernel A.Z) (ordinaryDatum.fibreHaar hG e) A.dz ν := by
  have : LocallyCompactSpace (kernel A.Z) := A.kernel_closed.locallyCompactSpace
  have : SecondCountableTopology (kernel A.Z) :=
    TopologicalSpace.Subtype.secondCountableTopology (kernel A.Z : Set N)
  have : (Measure.haar : Measure N).IsMulRightInvariant :=
    normOneHaarRightInvariant F G hG.smooth hG.connectedSpace
  obtain ⟨ν, hν⟩ := compatibleMeasureExists (kernel A.Z) A.kernel_closed Measure.haar A.dz
  exact ⟨_, hν.smul_ambient (ordinaryDatum.haarFactor_pos hG e).ne'⟩

/-- Measure on the quotient of the norm-one group by the central kernel,
for the given height coordinates and central Haar measure. -/
def ambientQuotient : Measure (LeftQuotient (kernel A.Z)) :=
  (ambient_exists A hG e).choose

theorem ambientQuotient_compatible :
    IsCompatible (kernel A.Z) (ordinaryDatum.fibreHaar hG e) A.dz (A.ambientQuotient hG e) :=
  (ambient_exists A hG e).choose_spec

theorem ambientQuotient_unique {ν : Measure (LeftQuotient (kernel A.Z))}
    (hν : IsCompatible (kernel A.Z) (ordinaryDatum.fibreHaar hG e) A.dz ν) :
    ν = A.ambientQuotient hG e :=
  IsCompatible.unique A.kernel_closed hν (A.ambientQuotient_compatible hG e)

end Ambient

end Langlands.TraceFormula.Ordinary.CentralDatum
