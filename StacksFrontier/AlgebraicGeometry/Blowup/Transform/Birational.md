# Birationality of the blowup in a nonzero ideal

Module `StacksFrontier.AlgebraicGeometry.Blowup.Transform.Birational`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an integral scheme X and a nonzero ideal sheaf I, `isBirational_blowUpToBase` proves that the blowup morphism is birational. The blowup is integral, and the blowup morphism induces a bijection on generic points (`bijOn_genericPoints_blowUpToBase`, Tag 0BFM), since the generic point of X lies outside the support of I. The blowup is an isomorphism over that complement; restriction identifies the stalk maps there with the original stalk maps, giving isomorphisms at the generic points.

The module docstring also announces a birationality criterion for morphisms into the blowup and a converse about effective Cartier divisors; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/Transform/Birational.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.apply_genericPoint_of_isBirational`, `AlgebraicGeometry.isBirational_of_comp_blowUpToBase`, `AlgebraicGeometry.isEffectiveCartierDivisor_of_isIso_blowUpToBase`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
