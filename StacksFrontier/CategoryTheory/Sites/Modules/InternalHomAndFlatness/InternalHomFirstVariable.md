# Precomposition in the sheaf internal Hom

Module `StacksFrontier.CategoryTheory.Sites.Modules.InternalHomAndFlatness.InternalHomFirstVariable`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O` be a sheaf of commutative rings in `CommRingCat.{max u v}` on a site `C : Type u` with `Category.{v} C`. For sheaves of `O`-modules, `sheafInternalHomMapLeft` sends a morphism `f : F′ ⟶ F` to the map `Hom_O(F, G) ⟶ Hom_O(F′, G)` of internal Hom sheaves (`siteSheafInternalHom`). It is the presheaf internal Hom map given by precomposition with `f`, read as a morphism of sheaves.

The module docstring announces left exactness of internal Hom in its first variable; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/InternalHomAndFlatness/InternalHomFirstVariable.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 1 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 6 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
