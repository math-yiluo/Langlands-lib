# Rees models and comparison of affine section rings

Module `StacksFrontier.AlgebraicGeometry.Blowup.ReesSituationComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A `ReesModel s I` is a relative Proj situation with, over each affine open `U`, additive equivalences identifying its degree-`n` pieces with `I(U)ⁿ`. The structure requires compatibility with multiplication, the degree-zero unit, restriction between affine opens, and scalar action by sections of the base. `reesSituationModel` supplies these data for the explicitly built situation `Stacks.Blowup.reesSituation`.

Given such a model, `compare` identifies each graded piece with the corresponding piece of `AlgebraicGeometry.reesSituation`, the situation built from the Rees algebra datum chosen by `Classical.choice`, via their common identification with `I(U)ⁿ`. The comparison preserves multiplication, the unit and scalar action. The proof checks these identities after mapping the pieces into the sections of the structure sheaf (`reesPiece_ext`), where the required computations are those of ordinary ideals.

`sectionHom` and `sectionInv` extend the degreewise comparisons to the direct-sum section rings. They are inverse by checking on the homogeneous summands, giving `sectionRingEquiv` over each affine open. The lemma `sectionHom_sectionRingBaseMap` checks compatibility with the base ring map out of `Γ(U,𝒪)`, using preservation of scalar multiples of the degree-zero unit. The construction here is at the level of affine section rings: the isomorphisms of gluing data and of the two relative Proj schemes over the base, and the consequences for Tags 02OS and 0806, which the module docstring announces, are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ReesSituationComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 46 declarations of the source file 29 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
