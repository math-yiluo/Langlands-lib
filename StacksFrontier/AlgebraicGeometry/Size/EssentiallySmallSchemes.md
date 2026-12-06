# Essential smallness of the schemes of a big fppf site

Module `StacksFrontier.AlgebraicGeometry.Size.EssentiallySmallSchemes`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The category of schemes used by a chosen big fppf site is essentially small in the scheme universe. The site has a cardinal cutoff on scheme size, and the instance `essentiallySmallSchemes` applies the essential smallness theorem for the corresponding cutoff category. It does not assert smallness of the unrestricted category of schemes.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Size/EssentiallySmallSchemes.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
