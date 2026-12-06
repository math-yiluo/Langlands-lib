# Finite type across slice sites

Module `StacksFrontier.AlgebraicGeometry.Cohomology.LocallyNoetherian.SliceTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module `M` on a scheme `X` and an open `U`, `M.over U` lives on the slice site over `U` while `M.restrict U.ι` lives on the scheme `U`; the two correspond under the equivalence `Scheme.Modules.overEquiv U`. The file carries finite type across this equivalence, through a general statement about pushforward along functors of sites. The module docstring also announces that finite type is local on an open cover; that theorem is not in this file.

## Main results

- `isFiniteType_pushforward`: let `G : D ⥤ C` be a functor of sites that is continuous, cocontinuous and a left adjoint, whose slice functors `Over.post G` are continuous, and let `φ` be an isomorphism from the structure sheaf of `D` to the pushforward of that of `C`, with an identification `η` of the unit modules. If `M` is of finite type, so is its pushforward along `φ`. Pullbacks are assumed in both categories, and so are sheafification instances on the slice sites (`WEqualsLocallyBijective` on the slices of both sites, `HasSheafify` on those of `D`).
- `isContinuous_overPost_of_isEquivalence`: for an equivalence `e : C ≌ D` whose functor is continuous, the slice functor `Over.post e.functor` over any object is continuous.
- `isFiniteType_overEquiv_inverse`: an `𝒪_U`-module of finite type on the open subscheme `U` is of finite type as a module on the slice site over `U`; this is `isFiniteType_pushforward` applied to the functor of `U.overEquivalence`.
- `isFinitePresentation_restrict`: restriction along an open immersion of schemes preserves finite presentation (via pullback, by a result of another file).

## Proof

The local generators of the pushforward are given over a cover indexed by triples `(Y, i, v)` with `v : G Y ⟶ P.X i` for chosen local generators `P` of `M`, the member at such a triple being `Y`; the covering condition is the cover-lifting property of a cocontinuous functor. Each generating family is the image of an original one, so finiteness is kept.

## Watch for

- The isomorphism of structure sheaves and the finite-type hypothesis are explicit arguments, not instances.
- There is no finite-presentation analogue of `isFiniteType_pushforward` here.
- The sites are small categories in universe `u` (`Category.{u}` on `Type u`).

## References

Tag 01XZ, Tag 01BW, Tag 01BQ.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/LocallyNoetherian/SliceTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.CoherentTFAE.isFiniteType_of_cover`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
