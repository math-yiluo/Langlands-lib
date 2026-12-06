# Covering fibres by closures from the generic fibre

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.CoveringFibres`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y be of finite type and η a generic point of Y. If subsets Z_i cover X_η, `AlgebraicGeometry.exists_open_fiber_covered_by_closures` gives a nonempty open V of Y over which every fibre is covered by the closures in X of the images of Z_i. The family need not be finite and the subsets need not be closed. `exists_open_forall_exists_specializes_generic_fiber` first supplies V on which every point above V specializes from a point of X_η. To obtain it, pass to the reduction of Y, which induces homeomorphisms on the base and the base-changed source, and apply generic flatness and the lifting of generalizations for flat morphisms (`exists_specializes_of_flat_resLE`). Each lifted point lies in one image of Z_i, and the corresponding closure contains its specialization. The module docstring also announces the corollary for an empty generic fibre, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [054Y](https://stacks.math.columbia.edu/tag/054Y) | `exists_open_fiber_covered_by_closures` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/CoveringFibres.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_open_isEmpty_fiber_of_isEmpty_generic_fiber`, `AlgebraicGeometry.exists_open_preimage_eq_bot_of_isEmpty_generic_fiber`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
