# Functoriality of iterated tensor powers of isomorphisms

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjTripleSectionsSetoid`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a monoidal category, the n-th tensor-power operation on isomorphisms preserves identity, inversion and composition (`Stacks.AmplePullbackPart1.natTensorPowCongr_refl`, `natTensorPowCongr_symm`, `natTensorPowCongr_trans`). Induct on n: the zeroth power is the unit and the successor tensors the preceding isomorphism with the original one, so the identities follow by bifunctoriality. No braiding is needed. The equations for the two cases of the recursion, the reflexivity, symmetry and transitivity of strict equivalence of graded maps, and the setoid that the module docstring announces are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleSectionsSetoid.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 3 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
