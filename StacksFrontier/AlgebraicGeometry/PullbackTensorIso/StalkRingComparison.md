# Comparing the two structure-sheaf stalk rings

Module `StacksFrontier.AlgebraicGeometry.PullbackTensorIso.StalkRingComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The stalk of a structure sheaf computed in commutative rings agrees after forgetting with its stalk computed in rings (`ringCatStalk`), by `stalkRingIso` and its ring-equivalence form `stalkRingEquiv`. The comparison identifies the two germ maps. For a module sheaf the two scalar actions agree under this ring isomorphism (`smul_stalkRingEquiv`): choose representatives of the scalar and the module germ on a common neighbourhood and compare multiplication before taking germs.

The resulting `stalkRestrictEquiv` is a linear equivalence between the two modules after restricting scalars, and is the identity on underlying elements. The module docstring also mentions the inverse-direction form of the scalar comparison, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PullbackTensorIso/StalkRingComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.PullbackTensorIso.smul_stalkRingEquiv_symm`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
