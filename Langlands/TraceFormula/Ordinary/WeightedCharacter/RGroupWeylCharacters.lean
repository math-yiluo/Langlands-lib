import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylSplitting
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupSemistandardCharacters

/-! # Central Schwartz traces from the inducing stabilizer -/

noncomputable section

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types true

universe u uV v w x

open Langlands.QuotientIntegration Langlands.AlgebraicGeometry.PointTopology
open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel

open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
open Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

open WeylOrbits WeylSections WeylDescent InvariantComparison Association

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

/-- The finite splitting covers of the scalar quotient supply packets with
trace formulas for all central characters inherited from the inducing action. -/
def HasSplittingCharacters {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {W : Type u} [Group W] {X : Type v} [AddCommGroup X] [Module ℂ X]
    {V : Type w} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (rationalPoints G) V}
    (M : Subgroup (rationalPoints G)) (π : Representation ℂ M X) (Ξ : rationalPoints G → ℝ)
    (b : InvariantPositiveForm ρ) (U : WeylAction W b.NormedCarrier) : Prop :=
  Nonempty U.Representatives ∧
  ∀ t : U.Representatives,
    LinearIndependent ℂ (U.op ∘ t.rep) ∧
    ∃ cocycle : CentralTwoCocycle U.R ℂˣ, WeylAction.HasMultiplier t cocycle ∧
      (∃ (E : Type u) (_ : Group E) (_ : Fintype E), Nonempty (Splitting cocycle E)) ∧
      ∀ (E : Type u) [Group E] [Fintype E] (s : Splitting cocycle E),
        ∃ R : Representation ℂ E V, SmoothBasis s.p.ker s.character b R ∧
          (∀ r, R r = (s.ξ r : ℂ)⁻¹ • U.op (t.rep (s.p r))) ∧
          ∃ T : E →* (b.HilbertCompletion →L[ℂ] b.HilbertCompletion),
            (∀ r v, T r (b.toHilbert v) = b.toHilbert (R r v)) ∧
            (∀ r x, ‖T r x‖ = ‖x‖) ∧
            IntertwiningBasis s.p.ker s.character b.completedRepresentation T ∧
            ∃ q : Packet s.p.ker s.character b.completedRepresentation T,
              Function.Injective q.classes ∧
              ∀ Z : Subgroup (rationalPoints G), Z ≤ Subgroup.center (rationalPoints G) →
                IsClosed (Z : Set (rationalPoints G)) → ∃ hZM : Z ≤ M,
                ∀ ζ : Z →* Circle, (∀ (z : Z) (v : X), π ⟨z.val, hZM z.property⟩ v =
                  (ζ z : ℂ) • v) →
                ∀ (N : ℕ) [Nonempty (Fin N)] (j : MatrixRepresentation G (Fin N)),
                  IsClosedSubgroup j →
                  ∀ (muG : Measure (rationalPoints G)) [muG.IsHaarMeasure]
                    (muZ : Measure Z) [muZ.IsHaarMeasure] [muZ.Regular] [muZ.IsMulRightInvariant]
                    [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
                    (muQ : Measure (LeftQuotient Z)), IsCompatible Z muG muZ muQ →
                    Packet.HasSchwartzCharacters.{_,_,_,x} q Z ζ Ξ
                      (centralInfHeight Z (rationalHeight (F := F) j)) muG muZ

/-- Every semistandard discrete-series orbit yields stabilizer packets
with central Schwartz traces and evaluation on the invariant quotient. -/
def WeylCharactersStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G)
    (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice S) (hν : IsGenericCocharacter i ν)
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
    (_hvertex : WeakExpansion.IsSpecialVertexCompact ν hi K)
    (T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F)))
    (a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme) (ha : ∀ p, IsSplitComponent (a p)),
    letI _hN (p : SemistandardSpectralIndex i) : ((chosenLeviModel p).splitCenter (a p)).Normal :=
      Subgroup.normal_of_le_center ((chosenLeviModel p).splitCenter_le_center (a p) (ha p))
    letI _hMeas (p : SemistandardSpectralIndex i) :
        MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p)) := borel _
    letI _hBorel (p : SemistandardSpectralIndex i) :
        BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p)) := ⟨rfl⟩
    let mu (p : SemistandardSpectralIndex i) := (chosenLeviModel p).sourceQuotientHaar (a p) K hK
    letI _hHaar (p : SemistandardSpectralIndex i) : (mu p).IsHaarMeasure :=
      (chosenLeviModel p).sourceQuotientHaar_isHaar (a p) K hK
    let d := CompactData.atMinimalIwasawa hG hi hν hK hPK
    let hdelta := rationalSemistandardModularNormalization hG hi
    Nonempty (WeylSectionComparisonData.{u, uV} a ha mu d hG) ∧
    ∀ (C : WeylSectionComparisonData.{u, uV} a ha mu d hG) (t : RationalSemistandardTheta.{u, uV} a ha mu),
      ∃ lift : WeylClasses C t → C.Lift t t.1,
        (∀ w, liftClass (d t.1) (C.centralizer_le t.1) (lift w) = w) ∧
        ∀ A : InvariantComparison.Representatives.{u, uV} a ha mu t,
          let E := fiberInduction t A
          Nontrivial E ∧ IsAdmissible E.representation ∧ IsUnitarizable A.val.obj.representation ∧
          ∃ _ : Group (InducingStabilizer C t lift A), StabilizerMultiplication C t lift A ∧
            ∀ b : InvariantPositiveForm A.val.obj.representation,
              let B := fiberInductionForm hG d hdelta t A b
              let e := fiberTensors hG d hdelta t A
              ∃ U : WeylAction (InducingStabilizer C t lift A) B.NormedCarrier,
                (∀ w, ∃ V : E.representation.Equiv E.representation, (∀ x, U.op w x = V x) ∧
                  ∀ z, e (stabilizerTerm C t (lift w.val) A z) =
                    coefficientTensorCongr (A := E) (B := E) V (e z)) ∧
                HasSplittingCharacters.{_,_,_,x} (levi t.1) A.val.obj.representation
                  (rationalXi hK hPK) B U

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
