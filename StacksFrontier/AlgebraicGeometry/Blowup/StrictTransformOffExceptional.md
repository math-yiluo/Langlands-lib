# The strict-transform inclusion off the exceptional locus

Module `StacksFrontier.AlgebraicGeometry.Blowup.StrictTransformOffExceptional`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ S and b : S' ⟶ S be morphisms of schemes and E ideal sheaf data on S'. For any open V of X ×_S S' contained in the complement of the inverse image of the support of E, `Stacks.StrictTransform.isIso_subschemeι_restrict` states that the closed immersion of the strict transform into X ×_S S' restricts to an isomorphism over V. No further hypothesis is needed: the defining ideal of the strict transform is the kernel ideal sheaf of the inclusion of that complement, so it pulls back to zero on V. This only compares the strict transform with the fibre product, not with S'.

The module docstring also announces the blowup case, local finite presentation of the strict transform over the blowup, and a unique lifting property; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformOffExceptional.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 2 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
