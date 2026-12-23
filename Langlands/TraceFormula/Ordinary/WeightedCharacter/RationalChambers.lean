import Langlands.TraceFormula.Ordinary.WeightedCharacter.TraceChambers
import Langlands.Representation.Plancherel.UnramifiedOperatorFamilies

/-! # From rational operators on compact pictures to unitary chamber maps -/

noncomputable section
open Filter Langlands.GMFamily Langlands.Plancherel
open scoped NNReal Topology

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open TraceChambers UnramifiedOperatorFamily
universe u t t' v w v' w'

/-- Local regularity in the algebra of unramified character evaluations.
The denominator on a chart works simultaneously for every input vector. -/
def RationalOnAxis {G : Type t} [Group G] [TopologicalSpace G]
    {ι : Type t'} (ν : ι → (G →* ℝ≥0ˣ))
    {X : Type u} [TopologicalSpace X] (χ : X → unramifiedCharacters ν)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {W : Type w} [AddCommGroup W] [Module ℂ W] (A : X → V →ₗ[ℂ] W) : Prop :=
  ∀ x, ∃ (U : Set (unramifiedCharacters ν)) (D : U → V →ₗ[ℂ] W),
    IsRationalOperatorOn U D ∧ ∀ᶠ y in 𝓝 x, ∃ h : χ y ∈ U, A y = D ⟨χ y, h⟩

/-- The space of pairs of parameters agreeing on the given wall coordinate. -/
def Aligned {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Submodule ℝ E) (v : a) : Set (StrongDual ℝ a × StrongDual ℝ a) :=
  {p | p.1 v = p.2 v}

/-- Rational compact models with generic norm and transition identities have
unique unitary extensions, analytic on the original columns, with the wall identities
everywhere on the real axis. -/
def RationalChambersStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E)
    {G : Type t} [Group G] [TopologicalSpace G] {ι : Type t'} (ν : ι → (G →* ℝ≥0ˣ))
    (χ : StrongDual ℝ a → unramifiedCharacters ν),
    (∀ g, Continuous fun x => unramifiedEvaluation ν g (χ x)) →
    χ 0 = 1 → (∀ x y, χ (x + y) = χ x * χ y) →
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V]
    {W : Finset E → Type w} [∀ S, AddCommGroup (W S)] [∀ S, Module ℂ (W S)]
    (A : ∀ S, StrongDual ℝ a → V ≃ₗ[ℂ] W S),
    (∀ S, RationalOnAxis ν χ (fun x => (A S x).toLinearMap)) →
    (∀ S ∈ parabolics R a, ∀ T ∈ parabolics R a, ∀ v : a, IsAdjacentAlong R a S T v →
      Dense {p : Aligned a v |
        (A T p.val.1).symm.trans (A S p.val.1) = (A T p.val.2).symm.trans (A S p.val.2)}) →
    ∀ {H : Type v'} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Finset E → Type w'} [∀ S, NormedAddCommGroup (K S)]
    [∀ S, InnerProductSpace ℂ (K S)] [∀ S, CompleteSpace (K S)]
    (i : V →ₗ[ℂ] H) (j : ∀ S, W S →ₗ[ℂ] K S), DenseRange i → (∀ S, DenseRange (j S)) →
    (∀ S, Dense {x | ∀ z, ‖j S (A S x z)‖ = ‖i z‖}) →
    ∃! N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S,
      (∀ S x z, N S x (i z) = j S (A S x z)) ∧ RankOneTransitions R a N ∧
      (∀ S, ∀ z ∈ LinearMap.range i, AnalyticOnNhd ℝ (fun x => N S x z) Set.univ) ∧
      (∀ S z, Continuous fun x => N S x z) ∧
      (∀ S z, Continuous fun x => (N S x).symm z)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
