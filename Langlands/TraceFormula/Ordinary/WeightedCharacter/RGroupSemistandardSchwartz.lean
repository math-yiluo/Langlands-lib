import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupRationalSchwartz
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardTemperedInductionAt
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionTargets

/-! # Central Schwartz estimates for a semistandard discrete-series induction -/

noncomputable section
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types true

open Langlands.QuotientIntegration
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

universe u w

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

/-- With the same special compact for all the semistandard parabolics, the
smooth induction has a pure spherical coefficient bound. Its completion
has central Schwartz data for each compatible inducing character. -/
def SemistandardSchwartzStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (_hG : IsConnectedReductive G)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G)
    (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice S) (_hν : IsGenericCocharacter i ν)
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
    (_hvertex : WeakExpansion.IsSpecialVertexCompact ν hi K)
    (p : SemistandardSpectralIndex i)
    (π : IrreducibleAdmissibleRep.{0,u,w} (k := ℂ) (G := levi p))
    (C : Subgroup (levi p)) [C.Normal] (hC : C ≤ Subgroup.center (levi p))
    [MeasurableSpace (levi p ⧸ C)] [BorelSpace (levi p ⧸ C)]
    (mu : Measure (levi p ⧸ C)) [mu.IsHaarMeasure],
    IsSquareIntegrableModCentralSubgroup C hC π.obj.representation mu →
    let A := (normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj π.obj
    HasXiBoundedCoefficients (rationalXi hK hPK) A.representation ∧
    ∀ Z : Subgroup (rationalPoints G), Z ≤ Subgroup.center (rationalPoints G) →
      IsClosed (Z : Set (rationalPoints G)) → ∃ hZM : Z ≤ levi p,
      ∀ ζ : Z →* Circle,
        (∀ (z : Z) (v : π.obj), π.obj.representation ⟨z.val, hZM z.property⟩ v =
          (ζ z : ℂ) • v) →
        ∀ (b : InvariantPositiveForm A.representation) (N : ℕ) [Nonempty (Fin N)]
          (ρ : MatrixRepresentation G (Fin N)), IsClosedSubgroup ρ →
          ∀ (muG : Measure (rationalPoints G)) [muG.IsHaarMeasure]
            (muZ : Measure Z) [muZ.IsHaarMeasure] [muZ.IsMulRightInvariant]
            [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
            (muQ : Measure (LeftQuotient Z)), IsCompatible Z muG muZ muQ →
            SchwartzData b.completedRepresentation Z ζ (rationalXi hK hPK)
              (centralInfHeight Z (rationalHeight (F := F) ρ)) muG muZ muQ

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
