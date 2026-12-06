# Comparison tools for minimal representatives

Module `StacksFrontier.Homology.Perfect.MinimalRepresentative.ElementarySplitting`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file holds five private supporting lemmas. `homotopyEquivOfDerivedIso`: two K-projective cochain complexes of R-modules whose images in the derived category are isomorphic are homotopy equivalent; maps out of a K-projective complex in the homotopy category are in bijection with maps in the derived category, so the isomorphism and its inverse lift and the lifts compose to identities. `restrictScalars_preservesEpimorphisms`, `projective_extendScalars` and `finite_extendScalars`: restriction of scalars preserves epimorphisms, and extension of scalars preserves projective and finite modules. `isIso_of_isIso_reduction`: if 1 + x is a unit for every x in an ideal I, a map between finite projective R-modules whose extension of scalars to R/I is an isomorphism is itself an isomorphism.

The module docstring announces the persistence of such homotopy equivalences after localization and the splitting of a bounded complex of finite free modules over a local ring into a minimal complex and elementary two-term complexes, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Perfect/MinimalRepresentative/ElementarySplitting.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 39 declarations of the source file 5 are kept. The 34 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
