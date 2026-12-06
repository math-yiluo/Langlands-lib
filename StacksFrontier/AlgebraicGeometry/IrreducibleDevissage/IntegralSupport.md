# The integral reduced subscheme of an irreducible closed subset

Module `StacksFrontier.AlgebraicGeometry.IrreducibleDevissage.IntegralSupport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an irreducible closed subset Z of a scheme X, `isIntegral_subscheme_vanishingIdeal_of_isIrreducible` shows that its vanishing ideal cuts out an integral scheme: its range is Z, so it is irreducible, and the vanishing-ideal subscheme is reduced. The theorem `exists_isIntegral_isClosedImmersion_range_eq` packages the resulting integral scheme and its closed immersion into X with range exactly Z. The vanishing of a coherent module under a power of the ideal sheaf of a closed set containing its support (Tag 01Y9), announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/IrreducibleDevissage/IntegralSupport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.IrreducibleDevissage.exists_isZero_idealPowSmul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
