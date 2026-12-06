# Reindexing integral tensor powers

Module `StacksFrontier.AlgebraicGeometry.InverseSection.Reindex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of commutative rings 𝒪 on a site (C, J) and an invertible sheaf of 𝒪-modules L, `Stacks.InverseSection.tensorPowReindexIso` turns an equality n = m of integer exponents into an isomorphism `tensorPow 𝒪 h𝒪 L n ≅ tensorPow 𝒪 h𝒪 L m`. It is transport along that equality (`eqToIso`), and needs only the category structure. The canonical pairing L ^⊗ 1 ⊗ L ^⊗ (-1) ≅ 𝒪 announced in the module docstring is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/InverseSection/Reindex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.InverseSection.tensorPowPairingIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
