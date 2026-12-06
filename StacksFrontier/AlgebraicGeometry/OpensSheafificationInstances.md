# Sheafification on the opens of a scheme

Module `StacksFrontier.AlgebraicGeometry.OpensSheafificationInstances`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For the site of opens of a scheme `X` (with the open-cover topology), `hasSheafifyOpens` supplies sheafification of abelian-group-valued presheaves. `wEqualsLocallyBijectiveOpens` identifies the weak equivalences of those presheaves with locally bijective maps. Both facts follow from the essentially small site results and are stated for abelian-group coefficients. Both are declared as local instances, so a file that imports this one must enable them with `attribute [local instance]`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/OpensSheafificationInstances.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
