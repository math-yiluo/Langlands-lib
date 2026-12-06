# The right-fraction diagram for a derived value

Module `StacksFrontier.CategoryTheory.Functor.Derived.Shift.ValueShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`RightFractionCat S X` is the category X/S for a morphism property S of a category D and an object X: the full subcategory of `Under X` on the arrows `s : X ⟶ X′` with s ∈ S, with commuting triangles as morphisms. `rightDiagram F S X` is the diagram X/S ⥤ D′ that forgets to `Under X`, takes the target and applies `F : D ⥤ D′`; `rightDiagram_obj` records, by `rfl`, that it sends s to F(X′). These need no hypotheses on D, D′, F or S.

The module docstring and its problem description announce Lemma 13.14.5 (Tag 05SU), the invariance of derived values under shifts and isomorphisms of objects; none of these results is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 2.6.4 | `RightFractionCat` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Functor/Derived/Shift/ValueShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 36 declarations of the source file 3 are kept. The 33 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 8 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 4 others belong to declarations left out.
