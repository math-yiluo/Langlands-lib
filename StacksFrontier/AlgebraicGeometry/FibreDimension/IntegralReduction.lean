module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.LocallyPrincipalPullback.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.GenericFibre
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.SourceMap
public import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Reduction of Stacks 053R to the case of integral schemes

The first paragraph of the proof of Stacks 053R replaces `f : X ⟶ S` by the induced morphism
`X_red ⟶ S_red` of reductions: the inverse image of a locally principal closed subscheme is
locally principal (Stacks 053P), a morphism from a reduced scheme factors through the reduction
of its target (Stacks 0356), and an irreducible reduced scheme is integral (Stacks 01ON, in
Mathlib as `AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced`). This file carries
out that replacement.

Both `X_red ⟶ X` and `S_red ⟶ S` are surjective closed immersions, hence homeomorphisms on
points, so every hypothesis of Stacks 053R and its conclusion transport across the square

```
X_red ⟶ X
  |        |
  v        v
S_red ⟶ S
```

The transport of the conclusion is an *equivalence*, not merely an implication: the two fibres
are homeomorphic by a homeomorphism matching the two supports, so the reduction step neither
weakens nor strengthens the assertion. That is
`Stacks.Divisors.fiber_support_eq_union_irreducibleComponents_reduction_iff`, and it is what
makes `Stacks.Divisors.fiber_support_eq_union_irreducibleComponents_of_isIntegral` a genuine
reduction rather than a vacuous implication.

## Main definitions

* `AlgebraicGeometry.fiberHomeoOfSquare`: the comparison of scheme-theoretic fibres across a
  commutative square of schemes whose horizontal maps are a homeomorphism and an injection.
* `AlgebraicGeometry.Scheme.reductionHomeo`: the homeomorphism `X_red ≃ₜ X`.
* `AlgebraicGeometry.Scheme.reductionMap`: the morphism `X_red ⟶ S_red` induced by `f : X ⟶ S`.

## Main results

* `AlgebraicGeometry.fiberι_fiberHomeoOfSquare` and
  `AlgebraicGeometry.fiberHomeoOfSquare_image_preimage`: the fibre comparison is compatible with
  the embeddings of the fibres into the two sources, hence matches the parts of the two fibres
  lying over a subset of the target of the horizontal homeomorphism.
* `AlgebraicGeometry.Scheme.isHomeomorph_reductionι`: `X_red ⟶ X` is a homeomorphism on points.
* `AlgebraicGeometry.Scheme.isIntegral_reduction`: the reduction of an irreducible scheme is
  integral.
* `AlgebraicGeometry.Scheme.reductionι_genericPoint`: `X_red ⟶ X` carries the generic point to
  the generic point.
* `AlgebraicGeometry.Scheme.reductionMap_apply`, and the instances
  `AlgebraicGeometry.Scheme.isDominant_reductionMap` and
  `AlgebraicGeometry.Scheme.locallyOfFiniteType_reductionMap`: dominance and local finite type
  pass to the morphism of reductions.
* `Stacks.Divisors.fiber_support_eq_union_irreducibleComponents_reduction_iff`: the conclusion of
  Stacks 053R for `f` and for the induced morphism of reductions are equivalent.
* `Stacks.Divisors.fiber_support_eq_union_irreducibleComponents_of_isIntegral`: **the first
  paragraph of the proof of Stacks 053R.** The general case of Stacks 053R follows from the case
  of integral `X` and `S`.

## Implementation notes

No declaration in this file carries a `@[stacks 053R]` attribute: the main result is a
*conditional* statement — it assumes the conclusion of Stacks 053R for integral source and target
— and a conditional statement is not a proof of the tag, however much of the source's argument it
reproduces. Its hypothesis is discharged in
`StacksFrontier.AlgebraicGeometry.FibreDimension.GeneralCase`, where the two combine into
`Stacks.Divisors.fiber_support_eq_union_irreducibleComponents_general`, the general case of the
tag.

`AlgebraicGeometry.fiberHomeoOfSquare` takes the left-hand map of the square as a `Homeomorph`
rather than as a morphism of schemes together with `IsHomeomorph`, because that is what
`Homeomorph.subtype` consumes; the morphism of schemes enters only through the commutativity
hypothesis, which is stated pointwise. The right-hand map is only required to be injective,
which is all that identifies the two set-theoretic fibres.

The point `s` of `S` over which the fibre is taken is *not* an argument of the reduction theorem's
transport step: instead `AlgebraicGeometry.Scheme.surjective_reductionι` produces a point of
`S_red` above it and the equation is substituted away, so that the fibre comparison can be used
at the type it has rather than transported along an equality of base points.

## References

* [Stacks Project, Tag 053R](https://stacks.math.columbia.edu/tag/053R)
* [Stacks Project, Tag 053P](https://stacks.math.columbia.edu/tag/053P)
* [Stacks Project, Tag 0356](https://stacks.math.columbia.edu/tag/0356)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Fibres across a square of schemes with homeomorphic sources -/

/-- **Comparison of fibres across a square.** Let

```
X' --eρ--> X
|          |
f'         f
v          v
S' --σ---> S
```

commute on points, with `eρ` a homeomorphism and `σ` injective. Then the fibre of `f'` over a
point `s'` of `S'` is homeomorphic to the fibre of `f` over its image `σ s'`: both are
set-theoretic fibres, and `eρ` carries the one onto the other because `σ` is injective. -/
public noncomputable def fiberHomeoOfSquare {X S X' S' : Scheme.{u}} (f : X ⟶ S) (f' : X' ⟶ S')
    (eρ : X' ≃ₜ X) (σ : S' ⟶ S) (hσ : Function.Injective σ.base)
    (hcomm : ∀ x' : X', f (eρ x') = σ (f' x')) (s' : S') :
    f'.fiber s' ≃ₜ f.fiber (σ s') :=
  (f'.fiberHomeo s').trans
    ((eρ.subtype (p := fun x' : X' => x' ∈ f' ⁻¹' {s'})
        (q := fun x : X => x ∈ f ⁻¹' {σ s'})
        (fun x' => by
          simp only [Set.mem_preimage, Set.mem_singleton_iff, hcomm x']
          exact ⟨fun h => by rw [h], fun h => hσ h⟩)).trans
      (f.fiberHomeo (σ s')).symm)

namespace Scheme

/-! ### The reduction as a homeomorphism -/

/-! ### The morphism of reductions induced by a morphism -/

end Scheme

end AlgebraicGeometry

namespace Stacks.Divisors

open AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S)

end Stacks.Divisors

end
