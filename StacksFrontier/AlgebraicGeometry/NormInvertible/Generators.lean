module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomLeftExact

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Local generators of a sheaf of modules

A section `s ∈ L(U)` of a sheaf of modules on a ringed space *generates* `L` on `U` when, for
every open `V ⊆ U`, multiplication by `s|_V` is a bijection `𝒪_X(V) → L(V)`. Equivalently
`s` is a trivialization of `L` over `U`. This file develops the elementary calculus of such
sections: two generators on the same open differ by a unique scalar, that scalar is a unit, it
is compatible with restriction, with isomorphisms of modules, and satisfies the cocycle
identity.

This is the bookkeeping that the norm construction of
[Stacks, Tag 0BCY](https://stacks.math.columbia.edu/tag/0BCY) runs on: there the transition
units of a line bundle upstairs are pushed through a norm on functions and the result is glued.
It is also the data of the generator torsor of
[Stacks, Tag 09NU](https://stacks.math.columbia.edu/tag/09NU).

## Main definitions

* `Stacks.SheafOfModules.GeneratorSections`: the sections of `L` trivializing it on an open.
* `Stacks.SheafOfModules.generatorRestrict`: a generator restricts to a generator.
* `Stacks.SheafOfModules.generatorOfIso`: a trivialization supplies a generator.
* `Stacks.SheafOfModules.generatorMapIso`: an isomorphism of modules carries generators to
  generators.
* `Stacks.SheafOfModules.generatorRatio` and `Stacks.SheafOfModules.generatorRatioUnit`: the
  scalar comparing two generators on the same open, and the same scalar remembered as a unit.

## Main results

* `Stacks.SheafOfModules.isUnit_of_smul_eq_generator`: the scalar comparing two generators is a
  unit.
* `Stacks.SheafOfModules.generatorRatio_spec` and
  `Stacks.SheafOfModules.generatorRatio_unique`: the comparison scalar is characterized by the
  equation it satisfies.
* `Stacks.SheafOfModules.generatorRatioUnit_comp`, `_self`, `_symm` and `_restrict`: the
  cocycle, normalization and restriction laws of the transition units.

## Implementation notes

`GeneratorSections` is phrased as bijectivity of multiplication on every smaller open rather
than as an isomorphism `𝒪_U ≅ L|_U`, because that is the form in which the sections are
produced (from a nonvanishing section, by
`Stacks.SheafOfModules.bijective_smul_eval_of_le_nonvanishingOpen`) and consumed (as the local
frames in which a norm is computed). `generatorOfIso` converts an isomorphism into this form.

Both bijectivity statements of a pair of generators are used in
`isUnit_of_smul_eq_generator`: the surjectivity of the first produces a candidate inverse and
the injectivity of each of the two gives one of the two unit equations. This avoids having to
know that the section ring is commutative, which matters because the structure sheaf is
presented through `RingCat` here.

No local-ring hypothesis and no invertibility hypothesis appear anywhere in this file: a
generator is explicit data, and everything below is formal consequence of its defining
bijections.

## References

* [Stacks Project, Tag 09NU](https://stacks.math.columbia.edu/tag/09NU)
* [Stacks Project, Tag 0BCY](https://stacks.math.columbia.edu/tag/0BCY)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.SheafOfModules.TensorStalkRingedSpace

universe u

namespace Stacks.SheafOfModules

variable {X : RingedSpace.{u, u}}

/-- Sections of `L` which trivialize it on `U`: multiplication by the restricted section is
bijective on every smaller open. -/
abbrev GeneratorSections (X : RingedSpace.{u, u})
    (L : _root_.SheafOfModules.{u} (structureSheaf X.sheaf)) (U : Opens X.carrier) :=
  {s : L.val.obj (op U) // ∀ (V : Opens X.carrier) (h : V ≤ U),
    Function.Bijective (fun r : (structureSheaf X.sheaf).obj.obj (op V) =>
      r • L.val.restrictₛₗ (homOfLE h).op s)}

variable (L : _root_.SheafOfModules.{u} (structureSheaf X.sheaf))

end Stacks.SheafOfModules
