import Langlands.Stabilization.Vanishing.GlobalForms
import Langlands.Stabilization.Vanishing.IteratedSplitting
import Langlands.Stabilization.Vanishing.OrbitClosure

/-! # The splitting and rearrangement for a missing Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical
open Langlands.Stabilization.Geometric Langlands.Endoscopy.Global

namespace Langlands.Stabilization.Vanishing

variable {F : Type} [Field F] [NumberField F] {S : Setting F}
  {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)} [Nonempty ↥V]
  {R : GroupScheme (Spec (CommRingCat.of F))} {r : R ⟶ S.twist.star.G}
  {D : LeviDatum ζ V r} {J : SourceTests S ζ V} {C : ZCover S}
  {P : Marking D J C} {α : Type}

/-- A test separately decomposed over places. The outside components are ignored. -/
abbrev SourceTests.Factors (J : SourceTests S ζ V) := ∀ v, (J.levels.tests ζ v).Test

abbrev SourceTests.product (J : SourceTests S ζ V) (f : J.Factors) : J.Test :=
  (J.levels.tests ζ).pureAt V f

/-- External inputs to the iteration. The stable forms on the last level use
one auxiliary embedding and one distribution over each projected tuple.
`split` is the two-block formula including the already evaluated factors. -/
structure StableSplitting (B : StableInduction P α) where
  chain : SplittingChain
  order : Fin (chain.depth + 1) ≃ ↥V
  tuple : chain.Last → PlacedTuple r V P.pos
  coordinates : ∀ i, Coordinates (chain.space chain.depth i).diag
    (splittingDiagonal (tuple i).U (tuple i).W (tuple i).inc)
  rows : ∀ i, (tuple i).Restrictions P.family
  distributions : ∀ i, α → (rows i).Forms
  partialValue : α → P.params.Lift → J.Factors → ∀ k, chain.I k → ℂ
  localValue : chain.Last → α → P.params.Lift → ∀ v : V, (J.levels.tests ζ v.val).Test → ℂ
  start : ∀ a x, (P.family x).group.IsRelevant → ∀ f,
    partialValue a x f 0 chain.root = B.summand a x (J.product f)
  split : ∀ a x, (P.family x).group.IsRelevant → ∀ f, chain.Recursion (partialValue a x f)
  finish : ∀ a x, (P.family x).group.IsRelevant → ∀ f i,
    partialValue a x f chain.depth i = ∏ v : V, localValue i a x v (f v.val)
  descent : ∀ a x, (P.family x).group.IsRelevant → ∀ f i,
    ∏ v : V, localValue i a x v (f v.val) = (rows i).term (distributions i a) x (J.product f)
  continuous : Submodule ℂ (J.Test →ₗ[ℂ] ℂ)
  determines : ∀ d ∈ continuous, (∀ f, d (J.product f) = 0) → d = 0
  top_mem : ∀ a x, B.summand a x ∈ continuous
  term_mem : ∀ i a x, (rows i).term (distributions i a) x ∈ continuous

namespace StableSplitting
variable {B : StableInduction P α} (L : StableSplitting B)

abbrev Supported := {i : L.chain.Last // L.chain.weight i ≠ 0}

abbrev term (i : L.chain.Last) (a : α) (x : P.params.Lift) : J.Test →ₗ[ℂ] ℂ :=
  (L.rows i).term (L.distributions i a) x

/-- Simultaneous closure and cancellation over the projection fibres of a
single supported tuple. -/
def Cancels (U : Finset P.params.Lift) (i : L.Supported) : Prop :=
  Finite (L.tuple i.val).A.quotient ∧
  ∃ shift : (L.tuple i.val).A.quotient →* P.H ⧸ P.params.fixedG,
    (L.tuple i.val).OnRepresentatives shift ∧
    (∀ x ∈ U, ∀ a, ∀ y, P.pos y = P.pos x * shift a → y ∈ U) ∧
    ∀ a f, ∑ x ∈ U, L.term i.val a x f = 0

end StableSplitting

/-- The coefficient support, (9.2) before summing in the ambient parameter,
and the rearrangement as sums on finite unions of orbits of (9.3). -/
def GlobalSplittingStatement {F : Type} [Field F] [NumberField F] {S : Setting F}
    {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)} [Nonempty ↥V]
    {R : GroupScheme (Spec (CommRingCat.of F))} (r : R ⟶ S.twist.star.G)
    (_missing : ¬ ComesFrom S.twist r) {D : LeviDatum ζ V r} {J : SourceTests S ζ V}
    {C : ZCover S} {P : Marking D J C} {α : Type} (B : StableInduction P α)
    (L : StableSplitting B) : Prop :=
  (∀ i : L.Supported, (L.tuple i.val).Active) ∧
  (∀ a x f, B.summand a x f = ∑ i, L.chain.weight i * L.term i a x f) ∧
  ∃ U : Finset P.params.Lift, P.support ⊆ U ∧ (∀ i, L.Cancels U i) ∧
    ∀ a f, B.total a f = ∑ i : L.Supported, L.chain.weight i.val * ∑ x ∈ U, L.term i.val a x f

end Langlands.Stabilization.Vanishing
