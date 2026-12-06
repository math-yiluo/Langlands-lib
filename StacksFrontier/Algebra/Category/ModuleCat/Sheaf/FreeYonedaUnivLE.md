# Local injectivity and surjectivity of the identity of a ring presheaf

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeYonedaUnivLE`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a presheaf of rings `R` on a category with Grothendieck topology `J`, `PresheafOfModules.isLocallyInjective_idRing` and `PresheafOfModules.isLocallySurjective_idRing` give local injectivity and local surjectivity of its identity map. They use the sectionwise injectivity and surjectivity of the identity, respectively. Both also take, from the section variables, the instance argument `∀ X, Small.{v} (R.obj X)` for a module universe `v`, which their proofs do not use. The module docstring describes a corepresentation of sections by a free module on a representable; the file does not state that corepresentation.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreeYonedaUnivLE.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 2 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
