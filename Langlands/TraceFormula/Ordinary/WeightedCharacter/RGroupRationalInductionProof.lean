import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupRationalInduction
import Langlands.BruhatTits.SpecialCompact.JointBasisProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSpecialCompactConstantTermPremises
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.StandardLeviArbitraryCompactXi
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalInducedFourierTransform
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.LeftHaarSquareIntegrableUnitarity
import Langlands.Representation.Aubert.General.RationalStandardInductionNonzero
import Langlands.Representation.Aubert.General.RationalInductionDualityReduction
import Langlands.Representation.Aubert.General.NormalizedInductionUnitarity

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.Induction
open Langlands.BruhatTits.SpecialCompact Langlands.HarishChandraSchwartz

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

universe u w

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

set_option maxHeartbeats 1600000 in
theorem rationalInduction : RationalInductionStatement.{u,w} := by
  intro F _ _ _ _ S G _ _ i ν hG hi hν
  obtain ⟨K₀, ho, hc, hPK, hbasis, -, hlevis⟩ :=
    exists_constantTermPremises_of_joint jointSpecialCompactBasisExistence hG hi hν
  let K : OpenSubgroup (rationalPoints G) := ⟨K₀, ho⟩
  refine ⟨K, hc, hPK, ?_⟩
  intro I roots M π C _ hC _ _ mu _ hsq A
  have hI := RationalPointFamily.rootSet_subset i ν I
  let h := isSemidirectDecomposition_standard hG hi hν hI
  have hU := isClosed_standardUnipotentPoints i ν roots
  have hproj : Continuous h.projection := continuous_projection_standard hG hi hν hI _
  have := locallyCompactSpace_standardParabolicPoints_rootSet hG hi hν I
  have := compactSpace_leftQuotient_standardParabolicPoints_rootSet hG hi hν I (K := K) hc hPK
  refine ⟨?_, normalizedInductionFunctor_obj_isAdmissible h hU hproj π.obj π.property.2, ?_, ?_⟩
  · have : Nontrivial π.obj := by
      have : π.obj.representation.IsIrreducible := π.property.1
      exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ M) π.obj.representation.asModule
    exact nontrivial_normalizedInduction h hU hproj π.obj
  · have hcof := compactOpenCofinal_standardLevi (i := i) (ν := ν) I (K := K) hc
    have hunit := isUnitarizable_of_irreducible_isSquareIntegrable_leftHaar C hC mu hcof hsq
      π.property.1
    exact normalizedInductionFunctor_obj_isUnitarizable_of_compactSpace h hU
      (isClosed_standardParabolicPoints_rootSet hG hi hν I)
      (fun g => RationalPointFamily.rationalReductiveUnimodularity F G hG standardCocharacter g)
      (modularCharacter_standardParabolicPoints hG hi hν I rfl hI) π.obj hunit
  · obtain ⟨hcover, hM⟩ := hlevis roots hI
    have hKMo : IsOpen (K₀.subgroupOf M : Set M) := ho.preimage continuous_subtype_val
    have hKMc : IsCompact (K₀.subgroupOf M : Set M) := isCompact_iff_compactSpace.mpr
      (compactSpace_subgroupOf_standardLevi (i := i) (ν := ν) (J := roots) hc)
    have hcoeff := hasXiBoundedCoefficients_standardLeviArbitraryCompact hG hi hν hI
      hKMo hKMc hM hc hbasis hcover π C hC mu hsq
    intro v ℓ
    have hm : normalizedCoefficientMap h hU π.obj (v ⊗ₜ[ℂ] ℓ) ∈
        LinearMap.range (normalizedCoefficientMap h hU π.obj) := ⟨_, rfl⟩
    rw [← range_rationalInducedCoefficientMap hG hi hν I (K := K) hc hPK π.obj π.property.2] at hm
    obtain ⟨Φ, hΦ⟩ := hm
    obtain ⟨c, hcpos, hb⟩ := norm_rationalInducedCoefficientMap_le_rationalXi hG hi hν I
      (K := K) hc hPK π.obj π.property.2 hM hcoeff Φ
    rw [hΦ] at hb
    exact ⟨c, hcpos, hb⟩

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
