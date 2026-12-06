# Spreading a partition of a generic fibre

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.FibreCover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact morphism and a generic point η of the target, two closed subsets of the source with disjoint traces on the generic fibre have disjoint traces over some open neighbourhood of η (`exists_open_fibers_disjoint_of_generic_disjoint`). The proof removes the image of their intersection near η using the generic-fibre criterion for a quasi-compact morphism.

When the morphism is also locally of finite type, `exists_open_fibers_covered_and_disjoint_by_closures` spreads a partition of the generic fibre into two closed pieces: the traces of their closures in the source cover and are disjoint in every fibre over a suitable open neighbourhood. The file also shows that the selected connected component of a fibre of a finite-type morphism is open and closed (`ConnectedAlongSection.isClopen_fiberComponent`), by Noetherianity of the fibre. These statements are local inputs for the sectioned locus.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 2.1.4 | `IsGenericPoint.mem_of_isOpen_of_nonempty` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/FibreCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
