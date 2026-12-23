import Langlands.Representation.Plancherel.RationalUnitaryPoleFactorization

/-! # Regular extensions of generic unitary intertwiners -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Plancherel
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open UnramifiedOperatorFamily

universe u v w

/-- A single polynomial operator fraction along a set of parameters, with
`P` specifying any additional restriction on the denominator. -/
def OperatorQuotient {G : Type*} [Group G] [TopologicalSpace G]
    {κ : Type*} {ν : κ → (G →* ℝ≥0ˣ)} {Y : Type*} (χ : Y → unramifiedCharacters ν)
    (P : unramifiedRegularFunctions ν → Prop)
    {V : Type v} [AddCommGroup V] [Module ℂ V] {W : Type w} [AddCommGroup W] [Module ℂ W]
    (A : Y → V →ₗ[ℂ] W) : Prop :=
  ∃ (b : unramifiedRegularFunctions ν) (N : unramifiedCharacters ν → V →ₗ[ℂ] W),
    P b ∧ IsPolynomialOperatorOn Set.univ (fun z => N z.val) ∧
    (∀ y, b.val (χ y) ≠ 0) ∧ ∀ y, N (χ y) = b.val (χ y) • A y

local instance pairTopology {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] : TopologicalSpace (rationalPoints M) :=
  rationalPointTopology F M.X

/-- Remove unitary poles of both directions of a generic unitary
equivalence on the unramified character group of a nonarchimedean Levi. -/
def RegularUnitaryPairStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom], IsConnectedReductive M →
    ∀ {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
      {W : Type w} [NormedAddCommGroup W] [NormedSpace ℂ W]
      (D : Set (unitaryUnramifiedCharacters (fun a => (rationalNormCharacters M a).toMul))),
    Dense D → ∀ A : D → V ≃ₗᵢ[ℂ] W,
    OperatorQuotient (fun z : D => unitaryToUnramified M z.val)
      (fun b => Nonempty (RationalUnitaryPoleFactorization M b))
      (fun z => (A z).toLinearIsometry.toLinearMap) →
    OperatorQuotient (fun z : D => unitaryToUnramified M z.val)
      (fun b => Nonempty (RationalUnitaryPoleFactorization M b))
      (fun z => (A z).symm.toLinearIsometry.toLinearMap) →
    ∃! B : unitaryUnramifiedCharacters (fun a => (rationalNormCharacters M a).toMul) →
        V ≃ₗᵢ[ℂ] W,
      (∀ z : D, B z.val = A z) ∧
      OperatorQuotient (unitaryToUnramified M) (fun _ => True)
        (fun z => (B z).toLinearIsometry.toLinearMap) ∧
      OperatorQuotient (unitaryToUnramified M) (fun _ => True)
        (fun z => (B z).symm.toLinearIsometry.toLinearMap) ∧
      (∀ v, Continuous fun z => B z v) ∧ (∀ w, Continuous fun z => (B z).symm w)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
