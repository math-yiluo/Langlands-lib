# Objects and differentials of the single-row complex

Module `StacksFrontier.Algebra.Homology.DerivedCategory.FunctorialInjectiveResolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a bounded below cochain complex M in an abelian category, the private identities `srz_X` and `srz_d` compute the objects and differentials of `singleRowZero M`: in each outer degree p the object is the stalk complex on Mᵖ in inner degree zero, and an outer differential is the corresponding stalk map of the differential of M. Both identities follow by unfolding the single-row construction. The functorial injective resolution in the module docstring is not constructed here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/FunctorialInjectiveResolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 137 declarations of the source file 2 are kept. The 135 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
