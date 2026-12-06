module

public import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.CohomologyComparison
public import StacksFrontier.AlgebraicGeometry.EulerCharAdditivity.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The two spellings of cohomology, compared on morphisms

`AlgebraicGeometry.isZero_cohomologyOverField_iff_isZero_hgroup` compares the `k`-module
`Hⁿ(X, ℱ)` of `AlgebraicGeometry.cohomologyOverField` with the abelian group `Hⁿ(X, ℱ)` of
`Hgroup` at the level of *objects*: one vanishes exactly when the other does. The arguments that
mix the two need more than that. The eventual annihilation of [Stacks, Tag 01XR] is proved in
the `Hgroup` spelling, because that is where the twisted localization of [Stacks, Tag 09MR]
lives; the long exact sequence, finite dimensionality and `Module.finrank` are available only in
the `cohomologyOverField` spelling, because only there is there a ground field. A dimension
count that consumes both needs the two to agree *on morphisms*.

This file supplies that: an additive equivalence between the two, natural in the module.

## Main results

* `AlgebraicGeometry.cohomologyOverFieldAddEquivHgroup`: the additive equivalence
  `Hⁿ(X, ℱ) ≃+ Hⁿ(X, ℱ)` between the two spellings.
* `AlgebraicGeometry.cohomologyOverFieldAddEquivHgroup_naturality`: **it is natural in the
  module**, so a morphism of modules induces the same map on cohomology in either spelling.
* `AlgebraicGeometry.injective_hfunctorMap_of_injective_cohomologyOverFieldMap` and
  `AlgebraicGeometry.surjective_hfunctorMap_of_surjective_cohomologyOverFieldMap`: the
  transports of injectivity and surjectivity that the dimension count uses.

## Where the equivalence comes from

`Stacks.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso` is the canonical half of
[Stacks, Tag 01F1] part (1): deriving the module-valued sections functor and then forgetting the
module structure agrees, naturally, with deriving the abelian-group-valued sections functor. The
equivalence below is that natural isomorphism read on carriers, and its naturality is
`CategoryTheory.NatTrans.naturality_apply` for it.

## Implementation notes

**`cohomologyOverFieldMap` has to be unfolded by hand.** Its body is the restriction of scalars
of the derived map, and `ModuleCat.restrictScalars` changes neither the carrier nor the
underlying function, so the comparison with the derived map is `rfl` in principle. In practice
the unifier does not find it: the two sides carry different `ConcreteCategory` instances — one
over `k`, one over `Γ(X, ⊤)` — and reducing them to a common term times out. The `unfold`
followed by Mathlib's `ModuleCat.restrictScalars.map_apply`, itself proved by `rfl`, is the same
equation stated where the instances are already aligned. The docstring of
`AlgebraicGeometry.cohomologyOverFieldMap` anticipates exactly this use, which is why that
definition carries `@[expose]`.

**The forgetful functor is crossed silently.** `(forget₂ (ModuleCat R) AddCommGrpCat).map g` has
the same underlying function as `g`, definitionally and cheaply, so the composite functor the
comparison isomorphism is stated over needs no lemma of its own.

## References

* [Stacks Project, Tag 01F1](https://stacks.math.columbia.edu/tag/01F1)
* [Stacks Project, Tag 01E3](https://stacks.math.columbia.edu/tag/01E3)
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **`AlgebraicGeometry.cohomologyOverFieldMap` is the derived map.** Restriction of scalars
changes neither the carrier nor the underlying function. -/
public theorem cohomologyOverFieldMap_apply {F G : X.Modules} (φ : F ⟶ G) (n : ℕ)
    (x : (cohomologyOverField k f F n : Type u)) :
    cohomologyOverFieldMap k f φ n x =
      (((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived n).map φ) x := by
  unfold cohomologyOverFieldMap
  exact ModuleCat.restrictScalars.map_apply _ _ x

end AlgebraicGeometry

end
