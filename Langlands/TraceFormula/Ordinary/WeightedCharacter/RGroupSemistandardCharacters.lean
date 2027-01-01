import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupSemistandardSchwartz
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupSchwartzCharacters

/-! # Central Schwartz trace formulas for semistandard induction -/

noncomputable section
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types true

open Langlands.QuotientIntegration Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

universe u e v w x

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

/-- The two continuous trace families, their normalizations and their evaluation
on the packet quotient and in any larger family of characters. -/
def Packet.HasSchwartzCharacters {E : Type e} [Group E] [Fintype E]
    {D : Subgroup E} {χ : D →* ℂˣ} {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : Representation ℂ G H} {R : E →* (H →L[ℂ] H)} (q : Packet D χ ρ R)
    (Z : Subgroup G) (ζ : Z →* Circle) (Ξ σ : G → ℝ) (muG : Measure G) [muG.IsHaarMeasure]
    (muZ : Measure Z) [muZ.IsHaarMeasure] : Prop :=
  (∀ a, (q.classes a).HasCharacter ζ) ∧
  ∃ (L : E → CentralSchwartz Ξ σ Z ζ →L[ℂ] ℂ)
    (θ : Label D χ → CentralSchwartz Ξ σ Z ζ →L[ℂ] ℂ),
    (∀ (r : E) (l : CentralSchwartz Ξ σ Z ζ →L[ℂ] ℂ),
      (∀ (f : CentralSchwartz Ξ σ Z ζ) (F : C_c(G, ℂ)),
        CentralLift.project muZ ζ F = (f : G → ℂ) →
          IsTraceClass ((R r).comp (q.integrated muG F)) ∧
          l f = operatorTrace ((R r).comp (q.integrated muG F))) ↔ l = L r) ∧
    (∀ (a : Label D χ) (l : CentralSchwartz Ξ σ Z ζ →L[ℂ] ℂ),
      (∀ (f : CentralSchwartz Ξ σ Z ζ) (F : C_c(G, ℂ)),
        CentralLift.project muZ ζ F = (f : G → ℂ) →
          (q.classes a).Traceable muG F ∧ l f = (q.classes a).character muG F) ↔ l = θ a) ∧
    (∀ a, θ a = (Fintype.card E : ℂ)⁻¹ • ∑ r : E, trace a r • L r) ∧
    (∀ r, L r = (InvariantSchwartz.virtualEval θ (virtual id r)).comp
      (InvariantSchwartz.projection θ)) ∧
    ∀ (P : Type x) (idx : Label D χ → P) (Θ : P → CentralSchwartz Ξ σ Z ζ →L[ℂ] ℂ),
      (∀ (a : Label D χ) (f : CentralSchwartz Ξ σ Z ζ) (F : C_c(G, ℂ)),
        CentralLift.project muZ ζ F = (f : G → ℂ) → Θ (idx a) f = (q.classes a).character muG F) →
      ∀ r, L r = (InvariantSchwartz.virtualEval Θ (virtual idx r)).comp
        (InvariantSchwartz.projection Θ)

/-- Every packet for an intertwining basis of the completion of this induction
has the central Schwartz trace formulas at the prescribed compact. -/
def SemistandardCharactersStatement : Prop :=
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
    ∀ Z : Subgroup (rationalPoints G), Z ≤ Subgroup.center (rationalPoints G) →
      IsClosed (Z : Set (rationalPoints G)) → ∃ hZM : Z ≤ levi p,
      ∀ ζ : Z →* Circle,
        (∀ (z : Z) (v : π.obj), π.obj.representation ⟨z.val, hZM z.property⟩ v =
          (ζ z : ℂ) • v) →
        ∀ (b : InvariantPositiveForm A.representation) (N : ℕ) [Nonempty (Fin N)]
          (ρ : MatrixRepresentation G (Fin N)), IsClosedSubgroup ρ →
          ∀ (muG : Measure (rationalPoints G)) [muG.IsHaarMeasure]
            (muZ : Measure Z) [muZ.IsHaarMeasure] [muZ.Regular] [muZ.IsMulRightInvariant]
            [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
            (muQ : Measure (LeftQuotient Z)), IsCompatible Z muG muZ muQ →
            ∀ (E : Type e) [Group E] [Fintype E] (D : Subgroup E) (χ : D →* ℂˣ)
              (R : E →* (b.HilbertCompletion →L[ℂ] b.HilbertCompletion)),
              IntertwiningBasis D χ b.completedRepresentation R →
              ∀ q : Packet D χ b.completedRepresentation R,
                Packet.HasSchwartzCharacters.{_,_,_,x} q Z ζ (rationalXi hK hPK)
                  (centralInfHeight Z (rationalHeight (F := F) ρ)) muG muZ

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
