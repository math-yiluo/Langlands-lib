# Site data for the locally ringed topos development

Module `StacksFrontier.CategoryTheory.Sites.Modules.LocallyRingedSites.StalkCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The structure `Stacks.Sheaves.LocallyRingedTopos.RingedTopos` packages a site, a category `C : Type u` with `Category.{u} C` and a topology `J`, together with a sheaf of commutative rings `O : Sheaf J CommRingCat.{u}`; the object, arrow and coefficient universes are all `u`. It is this file's own notion, distinct from `AlgebraicGeometry.RingedTopos`.

The comments of the file describe the stalk criterion for locally ringed morphisms (Tag 04H9) with its points, stalk maps and locally ringed condition; none of these is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 11.1.1 | `RingedTopos` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/LocallyRingedSites/StalkCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 77 declarations of the source file 7 are kept. The 70 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 6 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 6 others belong to declarations left out.
