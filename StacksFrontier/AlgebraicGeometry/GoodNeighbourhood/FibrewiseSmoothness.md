# Flatness of a zero scheme from a fibre

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.FibrewiseSmoothness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : P ⟶ S` be flat and locally of finite presentation, and let `g` be a global section of an invertible module on `P`. For `z` on its zero scheme, assume the fibre over `f z` has an integral open neighbourhood of the corresponding point and that the section pulled back to this open is nonzero. Then `exists_flat_zeroScheme_of_fibre` gives an open neighbourhood of `z` in `P` over which the zero scheme is flat over `S`.

The nonzero section cuts out an effective Cartier divisor on the integral fibre open. Local principality of the zero scheme in `P` then allows the fibrewise Cartier criterion (Stacks Project, Tag 062Y). Nonzero on the open does not mean nonvanishing at `z`. The conclusion is flatness; the smoothness step from the fibre, described in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/FibrewiseSmoothness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.mem_smoothLocus_and_fiberDimensionAt_of_fibre`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
