import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylBranchAngles
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylOrbitCompression
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylFixedDimension
import Langlands.Representation.Unitary.Completion
import Langlands.Representation.Aubert.General.InductionCarrierTransport

/-! # Dimension of the projective action from centered intertwining families -/

noncomputable section

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types true

universe u uV w v

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.Aubert.General Langlands.Plancherel Langlands.Jacquet
open Langlands.BruhatTits.DynamicUnipotentContainment
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

open WeylOrbits WeylDescent

/-- For all the Weyl branches suppose the individual intertwiners vary
continuously under scalar compact tests near the chosen center. A projective
action realized by returning some of these branches through the inducing
space has independent operators modulo its scalar subgroup. -/
def WeylInducedDimensionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G), IsMaximalSplitTorus i →
    ∀ (p : SemistandardSpectralIndex i) (_rp : CocharacterPresentation hG p) (d : CompactData p)
      (hc : torusCentralizer i ≤ p.levi) (A : CommGroupScheme (Spec (CommRingCat.of F)))
      (a : A.toGrp ⟶ (chosenLeviModel p).scheme) (ha : IsSplitComponent a)
      [((chosenLeviModel p).splitCenter a).Normal]
      [MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter a)]
      [BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter a)]
      (mu : Measure (levi p ⧸ (chosenLeviModel p).splitCenter a)) [mu.IsHaarMeasure]
      (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)),
    IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter a)
      ((chosenLeviModel p).splitCenter_le_center a ha) π.obj.representation mu →
    let W := SemistandardWeylConjugacyQuotient i p.toLevi p.toLevi hc
    let m := chosenLeviModel p
    let Z := Fin (rationalImageRank m.scheme) → Circle
    let Az := unitaryOrbitParameterRepresentative m.normCharacters π m.unitaryCoordinates.toMulEquiv
    let I := normalizedInductionFunctor (decomposition p) (isClosed_radical p)
    let E := I.obj π.obj
    let ev := fun (D : SmoothRep.{0,u,uV} ℂ (levi p)) (x : I.obj D) =>
      Induction.eval (parabolic p) (inducingRepresentation (decomposition p) (isClosed_radical p) D)
        x (1 : rationalPoints G)
    let κ := normalizedInductionCompactEquiv (decomposition p) d.compact
      (isClosed_radical p) (isClosed_parabolic p) d.isCompact d.factorization π.obj
    let κz := fun z : Z => unramifiedNormalizedInductionCompactEquiv (decomposition p) d.compact
      (isClosed_radical p) (isClosed_parabolic p) d.isCompact d.factorization m.normCharacters
      m.continuous_normCharacters d.projection_continuous
      (unitaryTorusParameter m.normCharacters m.unitaryCoordinates.toMulEquiv z) π.obj
    ∀ [Fintype W] (lift : W → CompactLift (p := p) (q := p) hc d.compact),
    (∀ i, liftClass d hc (lift i) = i) →
    let B := fun i => (conjugateBase hc d.compact (lift i) π).obj
    let Bz := fun i (z : Z) => (conjugateBase hc d.compact (lift i) (Az z).val).obj
    ∀ (U : ∀ i, E.representation.Equiv (I.obj (B i)).representation)
      (Uz : ∀ i, ∀ z : Z, (I.obj (Az z).val.obj).representation.Equiv (I.obj (Bz i z)).representation),
    (∀ i, ∃ O : Set Z, IsOpen O ∧ 1 ∈ O ∧
      ∀ x : CompactInductionPicture (decomposition p) d.compact π.obj,
        let f := fun z : Z => ev (Bz i z) (Uz i z ((κz z).symm x))
        f 1 = ev (B i) (U i (κ.symm x)) ∧
        ∀ φ : Module.Dual ℂ π.obj, ContinuousOn (fun z => φ (f z)) O) →
    ∀ (V : Type v) [NormedAddCommGroup V] [NormedSpace ℂ V] (j : E ≃ₗ[ℂ] V)
      (R : Type w) [Group R] [Finite R] (L : WeylAction R V) (tag : R → W),
    (∀ r, ∃ e : (B (tag r)).representation.Equiv π.obj.representation, ∃ c : ℂˣ,
      ∀ x : E, j (normalizedInductionEquivOfEquiv (decomposition p) (isClosed_radical p)
        (A := B (tag r)) (B := π.obj) e (U (tag r) x)) = (c : ℂ) • L.op r (j x)) →
    (∀ t : L.Representatives, LinearIndependent ℂ (L.op ∘ t.rep)) ∧
      Nat.card L.R = Module.finrank ℂ (Submodule.span ℂ (Set.range L.op))

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
