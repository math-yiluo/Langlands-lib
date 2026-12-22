import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalInducedCoefficients
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.OrbitCoefficientBound
import Langlands.Representation.Unitary.Basic

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.Induction
open Langlands.HarishChandraSchwartz

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

universe u w

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

/-- A single compact open subgroup gives the Xi estimate on all normalized inductions
from irreducible square-integrable standard Levi data. Each induction is nonzero,
admissible and unitarizable. -/
def RationalInductionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    {i : S.toGrp ⟶ G} {ν : cocharacterLattice S}
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν),
    ∃ (K : OpenSubgroup (rationalPoints G)) (hKc : IsCompact (K : Set (rationalPoints G)))
      (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G))),
      ∀ I : Finset (RationalPointFamily.SimpleRoot i ν),
      let roots := RationalPointFamily.rootSet i ν I
      let M := standardLeviPoints i ν roots
      ∀ (π : IrreducibleAdmissibleRep.{0,u,w} (k := ℂ) (G := M))
        (C : Subgroup M) [C.Normal] (hC : C ≤ Subgroup.center M)
        [MeasurableSpace (M ⧸ C)] [BorelSpace (M ⧸ C)]
        (mu : Measure (M ⧸ C)) [mu.IsHaarMeasure],
        IsSquareIntegrableModCentralSubgroup C hC π.obj.representation mu →
        let A := (normalizedInductionFunctor (G := rationalPoints G)
          (isSemidirectDecomposition_standard hG hi hν (RationalPointFamily.rootSet_subset i ν I))
          (isClosed_standardUnipotentPoints i ν roots)).obj π.obj
        Nontrivial A ∧ A.IsAdmissible ∧ IsUnitarizable A.representation ∧
          HasXiBoundedCoefficients (rationalXi hKc hPK) A.representation

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
