# Detecting invertibility on a coproduct through its summands

Module `StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.EilenbergWatts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`CategoryTheory.NatTrans.stacks_isIso_app_of_isColimit_cofan`: for a natural transformation `τ : G ⟶ H` between two functors, suppose a cofan `c` on a family of objects is taken to a colimit by each functor (`c` itself need not be a colimit) and `τ` on every summand is invertible. Then the comparison on the coproduct object is invertible. The inverse is determined by the inverses on the summands followed by the coproduct inclusions, and naturality and the two universal properties verify the inverse identities. This is a general ingredient for an Eilenberg–Watts argument; the module docstring announces the tensor-product representation theorem and the rigidity criterion, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/EilenbergWatts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 1 are kept. The 28 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.NatTrans.isIso_app_of_isColimit_cofan` is `CategoryTheory.NatTrans.stacks_isIso_app_of_isColimit_cofan` here.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
