# Projections in iterated base change

Module `StacksFrontier.AlgebraicGeometry.GlueingNearClosedPoints.SquareGlueing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a category with pullbacks, let f : A → B, g : B → D and X an object over D. `AlgebraicGeometry.pullbackComp_hom_app_left_fst` says that the comparison from pullback along g ∘ f to the iterated pullback commutes with their projections to X. The comparison is the conjugate of the composition isomorphism of the base-map functors, and the formula follows by simplification after unfolding it. `pullbackComp_inv_app_left_fst` gives the inverse equation by composing with the inverse isomorphism.

The functor between iso-comma categories, the glueing data of a commutative square, its canonical functor and the transport results announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GlueingNearClosedPoints/SquareGlueing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 2 are kept. The 22 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
