# The generic point lies in every nonempty open

Module `StacksFrontier.AlgebraicGeometry.Chow.MeromorphicSheafComparison.GenericStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X with irreducible underlying space and a nonempty open U, `genericPoint_mem_of_nonempty` states that U contains the generic point. Its closure is X, so the generic-point criterion for membership in an open reduces to nonemptiness of U. Nonemptiness of U is an instance argument. The module docstring announces that the generic stalk of a quasi-coherent module is a localization of every other stalk; that result and its definitions are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/MeromorphicSheafComparison/GenericStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.Divisors.genericStalkModule`, `Stacks.Divisors.isLocalizedModule_toGenericStalkₗ`, `Stacks.Divisors.primeCompl_genericPoint_eq_nonZeroDivisors`, `Stacks.Divisors.toGenericStalkₗ`, `Stacks.Divisors.toGenericStalkₗ_germ`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
