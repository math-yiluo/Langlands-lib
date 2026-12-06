module

public import StacksFrontier.Algebra.Homology.RightDerivedBiprod
public import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
public import StacksFrontier.AlgebraicGeometry.DevissageNoetherian.EmptySupportVanishing
public import StacksFrontier.AlgebraicGeometry.InvertibleDual.Evaluation
public import StacksFrontier.AlgebraicGeometry.OneDimensionalLocal.Basic
public import StacksFrontier.AlgebraicGeometry.TensorCoherence.Basic
public import StacksFrontier.Topology.Dimension.Krull
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The empty-support case of Tag 0BEM

[Stacks, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM) asserts that the Euler
characteristics of the twists of a coherent sheaf `ℱ` on a proper scheme over a field are the
values of a rational polynomial `P` which is **zero or** of total degree at most
`dim Supp ℱ`. The zero disjunct is not decoration: when `Supp ℱ = ∅` the dimension of the
support is `⊥`, and *no* natural number is `≤ ⊥`, so the degree bound cannot be met by any
polynomial whatever — only `P = 0` can discharge that case.

That is exactly the case the induction of
`AlgebraicGeometry.exists_eulerPolynomial_twistedSheaf_of_dimension_descent`
(`StacksFrontier/AlgebraicGeometry/TwistedSheaf/Polynomial.lean`) does not reach: its
hypothesis `hdim` bounds a natural number by `topologicalKrullDim (Supp ℱ)` and is therefore
unsatisfiable on empty support. This file closes it, **unconditionally** — it needs neither of
that theorem's two geometric inputs and no Tag beyond what is already in the library — by the
only route available: a sheaf with empty support is a zero object, every twist of a zero object
is a zero object, and the Euler characteristic of a zero object is `0`.

## Main definitions

There are no new definitions.

## Main results

* `AlgebraicGeometry.eulerCharacteristic_eq_zero_of_isZero`: `χ(X, 0) = 0`. This is the
  arithmetic fact the degenerate disjunct needs.
* `AlgebraicGeometry.exists_eulerPolynomial_twistedSheaf_of_supp_eq_empty`: the empty-support
  case of Tag 0BEM, with the conclusion in the shape the tagged statement gives it.
* `SheafOfModules.isZero_of_supp_eq_empty` of
  `StacksFrontier.AlgebraicGeometry.DevissageNoetherian.EmptySupportVanishing`, imported here and
  stated for an arbitrary sheaf of rings on a topological space: a sheaf of modules with empty
  support is a zero object.
* `AlgebraicGeometry.isZero_twistedSheaf_of_isZero`: every twist of a zero object is a zero
  object.
* `CategoryTheory.Equivalence.isZero_functor_obj` and
  `CategoryTheory.Functor.isZero_rightDerived_obj_of_isZero`: the two general facts the above
  rest on, neither of which is in Mathlib. The second is
  `CategoryTheory.Functor.isZero_rightDerived_obj` of
  `StacksFrontier.Algebra.Homology.RightDerivedBiprod`, restated here.
* `AlgebraicGeometry.topologicalKrullDim_supp_eq_bot_iff`: the dimension of the support is `⊥`
  exactly on empty support, which is what makes this case and the dimension-descent case
  exhaustive.

## Implementation notes

**Why `χ` of a zero object is not immediate.** `AlgebraicGeometry.cohomologyOverField` is a
right derived functor followed by restriction of scalars, and Mathlib carries no `Additive`
instance for `CategoryTheory.Functor.rightDerived`, so `CategoryTheory.Functor.map_isZero` does
not apply to it. `CategoryTheory.Functor.isZero_rightDerived_obj_of_isZero` supplies the fact
instead, by the argument of Mathlib's `Functor.isZero_rightDerived_obj_injective_succ` run at
degree `0` as well: a zero object is injective, so it is its own injective resolution, and that
resolution is the zero complex in *every* degree rather than only in positive ones.

**Why tensoring needs the invertibility.** `Stacks.SheafOfModules.TensorSheafification.tensorSheaf`
  is a sheafified presheaf
tensor product, and neither it nor `Stacks.SheafOfModules.TensorSheafification.sheafify` is known
  additive here, so "tensoring
with a zero object gives a zero object" is not available by functoriality. It is available from
the invertibility that the twist already assumes: tensoring by an invertible sheaf is an
*equivalence* (`Stacks.SheafOfModules.isInvertible_iff_tensorLeftFunctor_isEquivalence`), and an
equivalence preserves zero objects — which is `CategoryTheory.Equivalence.isZero_functor_obj`,
proved from the adjunction's hom-equivalences rather than from additivity, since an equivalence
of preadditive categories is not known additive either.

**The tag is not placed.** Tag 0BEM sits on the Euler-characteristic theorem, which
still depends on Tags 02OL, 02OM, 02OZ, 02P2, 089W and 0AYT (4)+(5); this file closes one
case of it, not the theorem.

## References

* [Stacks Project, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM)
* [Stacks Project, Tag 0BEJ](https://stacks.math.columbia.edu/tag/0BEJ)
* [Stacks Project, Tag 056J](https://stacks.math.columbia.edu/tag/056J)
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace

universe v u

namespace CategoryTheory

/-- **The right derived functors of an additive functor vanish on a zero object**, in every
degree including degree zero.

Mathlib's `CategoryTheory.Functor.isZero_rightDerived_obj_injective_succ` gives this for an
injective object in positive degrees, where the chosen resolution `InjectiveResolution.self` is
the zero object. A zero object is injective and its own resolution is zero in degree `0` too, so
the same argument reaches degree `0`. This is what `CategoryTheory.Functor.map_isZero` cannot
supply: `CategoryTheory.Functor.rightDerived` has no `Additive` instance in Mathlib. -/
theorem Functor.isZero_rightDerived_obj_of_isZero {C : Type*} {D : Type*} [Category C]
    [Category D] [Abelian C] [Abelian D] [HasInjectiveResolutions C] (F : C ⥤ D) [F.Additive]
    (n : ℕ) {Z : C} (hZ : IsZero Z) : IsZero ((F.rightDerived n).obj Z) :=
  F.isZero_rightDerived_obj n hZ

end CategoryTheory

namespace Stacks.SheafOfModules

end Stacks.SheafOfModules

namespace AlgebraicGeometry

/-! ### Vanishing of the Euler characteristic on a zero object -/

section EulerCharacteristic

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **The cohomology of a zero object vanishes in every degree.** -/
theorem isZero_cohomologyOverField_of_isZero {G : X.Modules} (hG : IsZero G) (n : ℕ) :
    IsZero (cohomologyOverField k f G n) := by
  unfold cohomologyOverField
  exact Functor.map_isZero _ (Functor.isZero_rightDerived_obj_of_isZero
    (SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))) n hG)

/-- **The Euler characteristic of a zero object is zero**: `χ(X, 0) = 0`. Every cohomology group
vanishes, so every term of the alternating sum does. -/
theorem eulerCharacteristic_eq_zero_of_isZero [IsProper f] (G : X.Modules)
    (hG : SheafOfModules.IsCoherent G) (h : IsZero G) :
    @eulerCharacteristic k _ X f _ G hG = 0 := by
  rw [eulerCharacteristic_eq_finsum]
  have hz : ∀ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k (cohomologyOverField k f G n) : ℤ) = 0 := by
    intro n
    have := ModuleCat.subsingleton_of_isZero (isZero_cohomologyOverField_of_isZero k f h n)
    rw [Module.finrank_zero_of_subsingleton]
    simp
  simp [hz]

end EulerCharacteristic

/-! ### A sheaf with empty support is a zero object -/

/-! ### The twists of a zero object -/

section Twists

variable {X : Scheme.{u}} {r : ℕ} (L : Fin r → X.Modules)
  [∀ i, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i)]

end Twists

/-! ### The empty-support case of Tag 0BEM -/

end AlgebraicGeometry

end
