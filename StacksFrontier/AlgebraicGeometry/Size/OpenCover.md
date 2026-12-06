# Estimating and transporting scheme size

Module `StacksFrontier.AlgebraicGeometry.Size.OpenCover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A cardinal bounds the size of a scheme if it bounds the countable cardinal, the number of affine opens, and the cardinalities of the section rings on every affine open (`Scheme.size_le_of_bounds`). Under an open immersion an affine open maps to an affine open and its section ring is unchanged; distinct opens have distinct images. This bounds the source size by the target size (the private `size_le_of_isOpenImmersion`). Applying this in both directions makes size invariant under scheme isomorphisms (`Scheme.size_congr`). The module docstring also announces the open-cover bound of Stacks 000Q and its consequences for open subschemes and coproducts, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Size/OpenCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 3 are kept. The 26 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
