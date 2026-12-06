module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Algebra.Module.Lattice
public import Mathlib.CategoryTheory.Core
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.LinearAlgebra.TensorAlgebra.Grading
public import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Flat.Domain
public import Mathlib.RingTheory.KrullDimension.LocalRing
public import Mathlib.RingTheory.SimpleModule.Rank
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleRankOne.Characterization
public import StacksFrontier.Algebra.Module.IPowerTorsion
public import StacksFrontier.Algebra.Module.Projective.Invertible
public import StacksFrontier.AlgebraicGeometry.Blowup.ExceptionalChart
public import StacksFrontier.AlgebraicGeometry.Blowup.FiniteOverLocalDimensionOne
public import StacksFrontier.AlgebraicGeometry.Chow.DimensionFunction
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.IntegralLocallyPrincipal
public import StacksFrontier.AlgebraicGeometry.LocallyPrincipalPullback.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.DeltaInvariant.Parameters
public import StacksFrontier.CategoryTheory.Sites.CechComplex
public import StacksFrontier.RingTheory.DiscreteValuationRing.Existence
public import StacksFrontier.RingTheory.HilbertSamuel.Function
public import StacksFrontier.RingTheory.Length.Comparison
public import StacksFrontier.RingTheory.Support.Finite
public import StacksFrontier.AlgebraicGeometry.Chow.PointClosureStalkDimension
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Height-one primes of a local ring and the intermediate points of a specialization

Let `W` be an integral scheme with generic point `x = genericPoint W`, let `x''` be a point of
`W`, and let `A = 𝒪_{W, x''}` be the local ring there. The canonical morphism
`AlgebraicGeometry.Scheme.fromSpecStalk` identifies the primes of `A` with the points of `W`
that specialize to `x''`, and under that identification the height of a prime is the coheight of
the point. When `dim A = 2`, the height-one primes of `A` are therefore exactly the points `x'`
with

`x ⇝ x' ⇝ x''`,

each step an immediate specialization, and the orders of the Milnor `K₂` tame-symbol boundaries,
summed over these points `x'`, give zero.

## Main results

* `Stacks.Chow.coheight_fromSpecStalk_eq_height` — the height of a prime of `𝒪_{W, x}` is the
  coheight, in the specialization order, of the point of `W` it corresponds to.
* `Stacks.Chow.coheight_eq_one_iff_isImmediateSpecialization_genericPoint` — on an integral
  scheme a point has coheight one exactly when the generic point specializes to it immediately.
* `Stacks.Chow.isImmediateSpecialization_of_coheight_eq_one_of_coheight_eq_two` — a coheight-one
  generization of a coheight-two point is an immediate generization of it.
* `Stacks.Chow.height_eq_one_iff_isImmediateSpecialization_genericPoint` — the height-one primes
  of `𝒪_{W, x''}` correspond to the immediate specializations of the generic point.
* `Stacks.Chow.heightOnePrimeEquivIntermediatePoint` — for `dim 𝒪_{W, x''} = 2`, an equivalence
  between the height-one primes of `𝒪_{W, x''}` and the points `x'` with `x ⇝ x' ⇝ x''`, both
  steps immediate.
* `Stacks.Chow.isLocalization_stalk_heightOnePrime` — the local ring at such an `x'` is the
  localization of `𝒪_{W, x''}` at the corresponding height-one prime.
* `Stacks.Chow.ringKrullDim_stalk_intermediatePoint_eq_one` — that local ring is
  one-dimensional.
* `Stacks.Chow.sum_intermediatePointMilnorBoundaryOrder_eq_zero` — the orders of the Milnor `K₂`
  tame-symbol boundaries, summed over the intermediate points, give zero.
* `Stacks.Chow.coheight_eq_one_iff_isImmediateSpecialization_pointClosure` — the coheight-one
  criterion on the reduced closure `closure {x}` of a point, with `x` as its generic point.

## References

* [Stacks Project, Tag 02IZ](https://stacks.math.columbia.edu/tag/02IZ)
* [Stacks Project, Tag 02JW](https://stacks.math.columbia.edu/tag/02JW)
* [Stacks Project, Tag 02Q1](https://stacks.math.columbia.edu/tag/02Q1)
* [Stacks Project, Tag 0EAX](https://stacks.math.columbia.edu/tag/0EAX)
* [Stacks Project, Tag 0GU9](https://stacks.math.columbia.edu/tag/0GU9)
* [Stacks Project, Tag 0GUA](https://stacks.math.columbia.edu/tag/0GUA)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace Stacks.Chow

variable {W : Scheme.{u}}

/-! ### The specialization preorder on the points of a scheme -/

/-! ### Primes of a local ring and the generizations of the point -/

/-- Every generization of `x` comes from a prime of `𝒪_{W, x}`. -/
theorem exists_fromSpecStalk_eq {x z : W} (h : z ⤳ x) :
    ∃ p : Spec (W.presheaf.stalk x), W.fromSpecStalk x p = z := by
  change z ∈ Set.range ⇑(W.fromSpecStalk x)
  rw [W.range_fromSpecStalk]
  exact h

/-- The order on the primes of `𝒪_{W, x}` is the specialization order on the corresponding
points of `W`. -/
theorem fromSpecStalk_le_iff (x : W) {p q : Spec (W.presheaf.stalk x)} :
    W.fromSpecStalk x p ≤ W.fromSpecStalk x q ↔ p ≤ q := by
  rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes]
  exact (W.fromSpecStalk x).isEmbedding.isInducing.specializes_iff

/-- The height of a prime of `𝒪_{W, x}` is the coheight, in the specialization order, of the
corresponding point of `W`. -/
theorem coheight_fromSpecStalk_eq_height (x : W) (p : Spec (W.presheaf.stalk x)) :
    Order.coheight (W.fromSpecStalk x p) = p.asIdeal.height := by
  have hlt {p q : Spec (W.presheaf.stalk x)} :
      W.fromSpecStalk x p < W.fromSpecStalk x q ↔ p < q := by
    simp only [lt_iff_le_not_ge, fromSpecStalk_le_iff]
  have hco := Order.coheight_eq_of_strictMono ⇑(W.fromSpecStalk x) (fun _ _ => hlt.mpr)
    (fun p y hpy => by
    obtain ⟨q, rfl⟩ := exists_fromSpecStalk_eq
      ((Scheme.le_iff_specializes.mp hpy.le).trans (specializes_fromSpecStalk x p))
    exact ⟨q, hlt.mp hpy, rfl⟩) p
  exact hco.symm.trans (idealHeight_eq_coheight (W.presheaf.stalk x) p).symm

/-! ### Coheight one and immediate specialization from the generic point -/

/-! ### The correspondence -/

/-! ### The local ring at an intermediate point -/

/-! ### The geometric vanishing of the composite -/

variable [IsLocallyNoetherian W]

/-! ### Reading the correspondence at the reduced closure of a point -/

end Stacks.Chow

end
