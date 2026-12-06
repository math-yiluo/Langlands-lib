# The sheaf of internal module homomorphisms

Module `StacksFrontier.CategoryTheory.Sites.Modules.InternalHomAndFlatness.SheafTensorHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`siteSheafInternalHom`: for two sheaves of modules `G` and `H` over a sheaf of commutative rings `O` in `CommRingCat.{max u v}` (modules at the same universe), it takes the presheaf internal Hom of their underlying module presheaves. Because the target `H` is a sheaf, this internal Hom already satisfies the sheaf condition (Tag 03EM) and needs no further sheafification; the definition pairs it with that sheaf condition.

The module docstring announces the tensor–internal-Hom correspondence `Hom(F ⊗_O G, H) = Hom(F, Hom_O(G, H))`; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/InternalHomAndFlatness/SheafTensorHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.PresheafOfModules.InternalHom.presheafTensorHomEquiv_section_apply`, `Stacks.SheafOfModules.InternalHom.sheafTensorHomEquivPlain`, `Stacks.SheafOfModules.InternalHom.sheafTensorHomEquivPlain_apply`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
