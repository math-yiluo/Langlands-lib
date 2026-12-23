import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupRationalInduction
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupSchwartz
import Langlands.TraceFormula.Ordinary.WeightedCharacter.CentralQuotientHeight
import Langlands.Representation.Unitary.Completion

open Langlands.QuotientIntegration
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel
open Langlands.HarishChandraSchwartz

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

universe u w

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

/-- For every standard square-integrable induction and every invariant positive
form, the completed representation has the central Schwartz estimates with the
actual spherical function and the minimum of the matrix height on each coset. -/
def RationalSchwartzStatement : Prop :=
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
        ∀ (Z : Subgroup (rationalPoints G)), Z ≤ Subgroup.center (rationalPoints G) →
          IsClosed (Z : Set (rationalPoints G)) → ∃ hZM : Z ≤ M,
          ∀ (ζ : Z →* Circle),
            (∀ (z : Z) (v : π.obj), π.obj.representation ⟨z.val, hZM z.property⟩ v =
              (ζ z : ℂ) • v) →
            ∀ (b : InvariantPositiveForm A.representation) (N : ℕ) [Nonempty (Fin N)]
              (ρmat : MatrixRepresentation G (Fin N)), IsClosedSubgroup ρmat →
              ∀ (muG : Measure (rationalPoints G)) [muG.IsHaarMeasure]
                (muZ : Measure Z) [muZ.IsHaarMeasure] [muZ.IsMulRightInvariant]
                [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
                (muQ : Measure (LeftQuotient Z)), IsCompatible Z muG muZ muQ →
                SchwartzData b.completedRepresentation Z ζ (rationalXi hKc hPK)
                  (centralInfHeight Z (rationalHeight (F := F) ρmat)) muG muZ muQ

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
