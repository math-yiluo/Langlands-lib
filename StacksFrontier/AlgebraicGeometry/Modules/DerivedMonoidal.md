# The symmetric monoidal derived category of scheme modules

Module `StacksFrontier.AlgebraicGeometry.Modules.DerivedMonoidal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The ringed-site derived tensor construction specializes to the derived category of modules on a scheme X. The definition `derivedMonoidal` gives its monoidal structure and `derivedSymmetric` its symmetry induced by the symmetry of cochain complexes with the Koszul sign. The definition `canonicalDerivedMonoidal` uses the version whose tensor is the chosen derived tensor product and whose unit is the structure module in degree zero. These are the ringed-site structures of Tag 0FPT applied at `X.sheaf`, for a given model `[HasDerivedCategory.{w} X.Modules]`, rather than a new construction of derived tensor; none of them is an instance. The lemmas stating the two on-the-nose identifications of `canonicalDerivedMonoidal`, and the identification of the modules on the ringed site of `X` with `X.Modules`, which the module docstring lists, are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/DerivedMonoidal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.curriedTensor_canonicalDerivedMonoidal`, `AlgebraicGeometry.Scheme.Modules.mod_sheaf_eq`, `AlgebraicGeometry.Scheme.Modules.tensorUnit_canonicalDerivedMonoidal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
