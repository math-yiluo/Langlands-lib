import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupPairedCharacters
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupSchwartzProduct

/-! # Paired characters of semistandard induction from compact lifts -/

noncomputable section
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types true

open Langlands.QuotientIntegration Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported ComplexConjugate
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

open InvariantSchwartz (virtualEval projection)
open CentralSchwartz (Product tensor)

universe u e v w y z

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

/-- A product trace prescription on tensors of centrally projected compact tests,
with pointwise conjugation in the second variable. -/
def OnLiftedTensors {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Nonempty (CompactOpenSubgroup G)] [MeasurableSpace G]
    {Z : Subgroup G} {ζ : Z →* Circle} {Ξ σ : G → ℝ}
    (hΞ : ∀ x, 0 < Ξ x) (hσ : ∀ x, 0 ≤ σ x) (μZ : Measure Z)
    (C : CentralSchwartz Ξ σ Z ζ ≃L⋆[ℂ] CentralSchwartz Ξ σ Z ζ⁻¹)
    (A B : C_c(G, ℂ) → ℂ) (l : Product Ξ σ Z ζ Ξ σ Z ζ⁻¹ →L[ℂ] ℂ) : Prop :=
  ∀ (f g : CentralSchwartz Ξ σ Z ζ) (F H : C_c(G, ℂ)),
    CentralLift.project μZ ζ F = (f : G → ℂ) → CentralLift.project μZ ζ H = (g : G → ℂ) →
      l (tensor hΞ hΞ hσ hσ f (C g)) = A F * conj (B H)

/-- The constituent pairings and the diagonal virtual trace are determined
by their compact lifts, also in ambient invariant quotients. -/
def Packet.HasCanonicalPairs {E : Type e} [Group E] [Fintype E]
    {D : Subgroup E} {χ : D →* ℂˣ} {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Nonempty (CompactOpenSubgroup G)]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : Representation ℂ G H} {R : E →* (H →L[ℂ] H)} (q : Packet D χ ρ R)
    (Z : Subgroup G) (ζ : Z →* Circle) (Ξ σ : G → ℝ)
    (hΞ : ∀ x, 0 < Ξ x) (hσ : ∀ x, 0 ≤ σ x)
    (muG : Measure G) [muG.IsHaarMeasure] (μZ : Measure Z) [μZ.IsHaarMeasure] : Prop :=
  Packet.HasPairedCharacters.{e,v,w,y,z} q Z ζ Ξ σ hΞ hσ muG μZ ∧
  ∃ (C : CentralSchwartz Ξ σ Z ζ ≃L⋆[ℂ] CentralSchwartz Ξ σ Z ζ⁻¹)
    (T : Label D χ × Label D χ → Product Ξ σ Z ζ Ξ σ Z ζ⁻¹ →L[ℂ] ℂ),
    (∀ f x, C f x = conj (f x)) ∧
    (∀ a b l, OnLiftedTensors hΞ hσ μZ C ((q.classes a).character muG)
      ((q.classes b).character muG) l ↔ l = T (a,b)) ∧
    (∀ (r : E) l, let A := fun F => operatorTrace ((R r).comp (q.integrated muG F))
      OnLiftedTensors hΞ hσ μZ C A A l ↔
        l = (virtualEval T (diagonal id id r)).comp (projection T)) ∧
    ∀ (P : Type y) (Q : Type z) (idx : Label D χ → P) (d : P → Q)
      (Θ : P × Q → Product Ξ σ Z ζ Ξ σ Z ζ⁻¹ →L[ℂ] ℂ),
      (∀ a b, OnLiftedTensors hΞ hσ μZ C ((q.classes a).character muG)
        ((q.classes b).character muG) (Θ (idx a, d (idx b)))) →
      DiagonalEvaluation idx d Θ ∧ ∀ r F,
        virtualEval Θ (diagonal idx d r) (projection Θ F) =
          virtualEval T (diagonal id id r) (projection T F)

/-- Paired trace formulas on the full two-place test space at a special compact. -/
def SemistandardPairedStatement : Prop :=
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
                let Ξ := rationalXi hK hPK
                let σ := centralInfHeight Z (rationalHeight (F := F) ρ)
                ∃ (_ : Nonempty (CompactOpenSubgroup (rationalPoints G)))
                  (hΞ : ∀ x, 0 < Ξ x) (hσ : ∀ x, 0 ≤ σ x),
                  Packet.HasCanonicalPairs.{_,_,_,y,z} q Z ζ Ξ σ hΞ hσ muG muZ

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
