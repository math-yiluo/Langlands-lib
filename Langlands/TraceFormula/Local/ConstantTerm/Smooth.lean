import Langlands.TraceFormula.Local.ConstantTerm.Basic
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! # The constant term on smooth compactly supported functions over real Lie groups -/

noncomputable section

namespace Langlands.TraceFormula.Local.ConstantTerm

open MeasureTheory Topology Langlands.Endoscopy
open scoped NNReal ENNReal Manifold

universe u v w z

section Smooth

variable {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} (B : TwistedSpace G X)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H G]

/-- A function on a twisted space under a real Lie group is smooth when it is smooth in every
orbit chart `g ↦ g δ`. -/
def SmoothFunction (f : X → ℂ) : Prop :=
  ∀ δ, ContMDiff I 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (fun g => f (B.left g δ))

/-- A twisted space under a real Lie group is smooth when every twisted adjoint automorphism
`ad δ` (defined by `δ g = ad(δ)(g) δ`) is smooth. -/
def SmoothTwist : Prop :=
  ∀ δ, ContMDiff I I (⊤ : ℕ∞) (B.ad δ)

end Smooth

section Derivative

variable {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} (B : TwistedSpace G X)

/-- The derivative of `f` along a one-parameter subgroup `γ` of `G` acting on the right:
`(D_γ f)(x) = d/dt f(x γ(t))` at `t = 0`. -/
def rightDeriv (γ : Multiplicative ℝ →ₜ* G) (f : X → ℂ) (x : X) : ℂ :=
  deriv (fun t : ℝ => f (B.right x (γ (Multiplicative.ofAdd t)))) 0

/-- The iterated derivative `D_{γ₁} ⋯ D_{γₙ} f` along a list `[γ₁, …, γₙ]` of one-parameter
subgroups. -/
def iteratedRightDeriv (l : List (Multiplicative ℝ →ₜ* G)) (f : X → ℂ) : X → ℂ :=
  l.foldr (fun γ g => rightDeriv B γ g) f

end Derivative

/-- Smoothness. Let `G` and `M` be real Lie groups, let the twisted spaces be smooth and the Levi
embedding `i` smooth. For a continuous character `ω` and a smooth compactly supported function `f`
on `X`, the constant term is smooth on `Y`. -/
def ConstantTermSmoothStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H G]
    [IsManifold I (⊤ : ℕ∞) G] [LieGroup I (⊤ : ℕ∞) G]
    {X : Type v} [TopologicalSpace X] [T2Space X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type w} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [ChartedSpace H' M]
    [IsManifold I' (⊤ : ℕ∞) M] [LieGroup I' (⊤ : ℕ∞) M]
    {Y : Type z} [TopologicalSpace Y] [T2Space Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : LeviChart B C),
    SmoothTwist B I → SmoothTwist C I' → ContMDiff I' I (⊤ : ℕ∞) P.i →
    ∀ (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure]
      (ω : G →* ℂˣ), Continuous ω →
    ∀ f : X → ℂ, SmoothFunction B I f → HasCompactSupport f →
      SmoothFunction C I' (P.constantTerm dg dm ω f)

/-- Continuity in the topologies of smooth compactly supported functions. In the setting of
`ConstantTermSmoothStatement`, for every compact `S ⊆ X` there is a compact `T ⊆ Y` containing
the support of the constant term of every function supported in `S`, and every seminorm
`sup |D_{γ₁} ⋯ D_{γₙ} f_{M,ω}|` on `Y` is bounded on functions supported in `S` by a constant
times the maximum of finitely many seminorms `sup |D_{γ'₁} ⋯ D_{γ'ₘ} f|` on `X`. -/
def ConstantTermSeminormStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H G]
    [IsManifold I (⊤ : ℕ∞) G] [LieGroup I (⊤ : ℕ∞) G]
    {X : Type v} [TopologicalSpace X] [T2Space X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {E' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type w} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [ChartedSpace H' M]
    [IsManifold I' (⊤ : ℕ∞) M] [LieGroup I' (⊤ : ℕ∞) M]
    {Y : Type z} [TopologicalSpace Y] [T2Space Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : LeviChart B C),
    SmoothTwist B I → SmoothTwist C I' → ContMDiff I' I (⊤ : ℕ∞) P.i →
    ∀ (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure]
      (ω : G →* ℂˣ), Continuous ω → ∀ S : Set X, IsCompact S →
    ∃ T : Set Y, IsCompact T ∧
      (∀ f : X → ℂ, (∀ x, f x ≠ 0 → x ∈ S) →
        ∀ y, P.constantTerm dg dm ω f y ≠ 0 → y ∈ T) ∧
      ∀ l : List (Multiplicative ℝ →ₜ* M),
        ∃ (L : Finset (List (Multiplicative ℝ →ₜ* G))) (c : ℝ),
          ∀ f : X → ℂ, SmoothFunction B I f → (∀ x, f x ≠ 0 → x ∈ S) →
          ∀ a : ℝ, (∀ l' ∈ L, ∀ x, ‖iteratedRightDeriv B l' f x‖ ≤ a) →
            ∀ y, ‖iteratedRightDeriv C l (P.constantTerm dg dm ω f) y‖ ≤ c * a

/-- The statements on smooth compactly supported functions over real Lie groups, together. -/
def ConstantTermSmoothnessStatement : Prop :=
  ConstantTermSmoothStatement.{u, v, w, z} ∧ ConstantTermSeminormStatement.{u, v, w, z}

end Langlands.TraceFormula.Local.ConstantTerm
