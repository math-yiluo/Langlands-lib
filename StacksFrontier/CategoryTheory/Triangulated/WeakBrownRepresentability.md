# Weak Brown representability from a generating family

Module `StacksFrontier.CategoryTheory.Triangulated.WeakBrownRepresentability`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let D be triangulated with coproducts, and let E be a family detecting nonzero objects by incoming nonzero morphisms. Assume every map from one member of E to a countable coproduct factors through a countable coproduct of members of E, with maps into the corresponding summands. Then every contravariant cohomological functor on D with values in abelian groups that takes coproducts of the stipulated size to products is represented by an object of D.

The theorem `exists_iso_preadditiveYoneda_of_generating_of_factorsThroughSigma` first passes to a shift-closed family. It starts with a coproduct of generators carrying a class whose evaluation is surjective on the generators. Successive cones kill the kernels of these evaluations. The countable factorization assumption controls the telescope of these extensions, giving bijections on the generators; generation and the cohomological condition extend the resulting Yoneda comparison to all objects.

In Lean, `E : ι → D` with `ι : Type w`, `D` has coproducts indexed by `Type (max w v)` (`v` the universe of morphisms), `H : Dᵒᵖ ⥤ AddCommGrpCat.{v}` is cohomological in the form `H.IsHomological`, and `H` preserves limits of shape `Discrete J` for `J : Type (max w v)`. The conclusion is an object `X` with an isomorphism `preadditiveYoneda.obj X ≅ H`. The statement assumes `IsTriangulated D`, but the proof uses only the pretriangulated axioms; the generation condition is asked of `E` itself, not of its shifts.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0GYG](https://stacks.math.columbia.edu/tag/0GYG) | `exists_iso_preadditiveYoneda_of_generating_of_factorsThroughSigma` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/WeakBrownRepresentability.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
