# Local surjectivity of the Rees pullback map

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.ReesComapLocallySurjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an arbitrary map g to an affine base with ideal sheaf K, the comparison from the algebra pullback of the Rees algebra sheaf of K to the Rees algebra sheaf of the extended ideal is locally surjective. On each affine open in the source, sections of each power of the extended ideal are sums of scalar multiples of images of sections of the corresponding original power. Including those homogeneous sections and the scalar sections puts every piece in the image. The affine section decomposition and affine-open cover give local surjectivity of the sheaf map.

The result is specialized to the ideal sheaf induced by an ideal of a ring on its spectrum. No flatness assumption on g is needed; the assertion is local surjectivity, with surjectivity on sections over affine opens, not an isomorphism. The consequence for Rees finiteness of cohomology, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/ReesComapLocallySurjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 16 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.FormalFunctions.isCohomologyReesFiniteOfGradedModule_of_isCoherent`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
