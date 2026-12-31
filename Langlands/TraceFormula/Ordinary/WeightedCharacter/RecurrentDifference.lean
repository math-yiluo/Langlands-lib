import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Finite differences of functions on compact quotients -/

noncomputable section
open Filter

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v

/-- Take successive additive differences in the indicated directions. -/
def wallDifferences {A : Type u} [AddCommGroup A] (D : List A) (f : A → ℝ) : A → ℝ :=
  D.foldl (fun g b x => g (x + b) - g x) f

/-- For a function descending to a compact quotient and continuous at a
residual set of points, vanishing mixed differences with identical first
translates force the first difference to vanish on a residual set. -/
def RecurrentDifferenceStatement : Prop :=
  ∀ {A : Type u} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (Z : A → G), IsOpenQuotientMap Z →
    ∀ (d : A) (a : G), (∀ x, Z (x + d) = Z x * a) →
    ∀ f : A → ℝ, (∀ x y, Z x = Z y → f x = f y) →
    (∀ᶠ x in residual A, ContinuousAt f x) →
    ∀ D : List A, (∀ b ∈ D, ∀ᶠ x in residual A, f (x + b) = f (x + d)) →
      (∀ᶠ x in residual A, wallDifferences D f x = 0) →
      ∀ᶠ x in residual A, f (x + d) = f x

end Langlands.TraceFormula.Ordinary.WeightedCharacter
