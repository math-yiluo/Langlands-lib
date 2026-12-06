# Finite type algebras are essentially of finite type

Module `StacksFrontier.RingTheory.Dualizing.UniversallyCatenary`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Dualizing.isEssentiallyOfFiniteType_of_finiteType` regards a finite type algebra as its own localization at the submonoid of units. For commutative rings `A`, `C` in one universe and an `A`-algebra `C` of finite type, it states `IsEssentiallyOfFiniteType A C (algebraMap A C)`; the witness is `C` itself with the localization at `IsUnit.submonoid C`, for the algebra structure induced by `algebraMap A C`.

The module docstring announces that a Noetherian ring with a dualizing complex is universally catenary; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/UniversallyCatenary.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `Dualizing.catenaryOrder_of_catenarySpace`, `Dualizing.isUniversallyCatenary_of_isDualizingComplex`, `Dualizing.ringCatenary_of_catenarySpace`, `Dualizing.ringCatenary_of_dimensionFunction`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
