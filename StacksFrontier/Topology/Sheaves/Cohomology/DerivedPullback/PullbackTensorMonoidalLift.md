# The monoidal structure of module sheaves on a ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.PullbackTensorMonoidalLift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed space Z, `monoidalModules` equips the category of `𝒪_Z`-modules with the monoidal structure whose product is the sheaf tensor product and whose unit is the structure module. It is the structure given by `SheafOfModules.monoidalCategorySheafTensor` applied to the structure sheaf of Z, supplied as a local instance.

The module docstring announces the identification of the comparison of total tensor complexes of a pullback with a tensorator, and its unit coherences; the file holds none of them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorMonoidalLift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 1 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
