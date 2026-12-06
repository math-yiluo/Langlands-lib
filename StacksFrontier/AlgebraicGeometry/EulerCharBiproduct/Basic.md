# Coherence of a finite biproduct

Module `StacksFrontier.AlgebraicGeometry.EulerCharBiproduct.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a family E of coherent modules on a scheme, indexed by a finite type J in `Type`, `SheafOfModules.isCoherent_biproduct` proves that the biproduct ⨁ E is coherent; the existence of the biproduct is a typeclass argument `[HasBiproduct E]`. The induction on cardinality starts with the zero object. At a nonempty stage, the projection to one summand is a split epimorphism, with kernel isomorphic to the biproduct of the other summands. The kernel short exact sequence then gives coherence of the whole biproduct, since coherent modules form a weak Serre class and hence are closed under extensions.

The Euler characteristic formulas for biproducts that the module docstring announces are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/EulerCharBiproduct/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 5 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.eulerCharacteristic_biprod`, `AlgebraicGeometry.eulerCharacteristic_biproduct`, `AlgebraicGeometry.eulerCharacteristic_biproduct_aux`, `AlgebraicGeometry.isZero_cohomologyOverField_biprod`, `AlgebraicGeometry.isZero_cohomologyOverField_biproduct`, `AlgebraicGeometry.isZero_cohomologyOverField_biproduct_aux`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
