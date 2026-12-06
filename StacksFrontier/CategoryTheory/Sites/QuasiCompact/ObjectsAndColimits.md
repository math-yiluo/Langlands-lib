# Sections of filtered colimits of sheaves of sets

Module `StacksFrontier.CategoryTheory.Sites.QuasiCompact.ObjectsAndColimits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a filtered diagram `F : I ⥤ Sheaf J (Type max u v)` (with `HasColimitsOfShape I (Type max u v)`) and an object U, the canonical map `colimit.post` from the filtered colimit of sections over U to the sections over U of the sheaf colimit is injective if all transition maps are monomorphisms, and also if U is quasi-compact. The theorem `injective_and_bijective_colimit_post_sheafSections` further proves bijectivity when both conditions hold. Another sufficient condition for bijectivity, without monomorphism transitions, is that every covering sieve contains the sieve of a finite covering family whose pairwise fibre products exist and are quasi-compact; this condition is also named `HasFiniteQuasiCompactCoverings`, though the theorem writes it out. The four statements are the four conjuncts of the theorem.

The underlying presheaf colimit is pointwise, while the sheaf colimit is its sheafification. Local comparisons with stages use this sheafification map. A finite collection of stages can be moved to a common one by filteredness. Quasi-compactness makes local equalities testable on a finite family, and in the final case it also controls the overlaps on which the lifted sections must agree.

Two further module docstrings in the file announce the comparison of quasi-compact objects of the site with quasi-compact sheafified representables in the topos (Stacks 0D06) and the analogue for global sections on a quasi-compact topos (Stacks 0GMR); neither result is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0738](https://stacks.math.columbia.edu/tag/0738) | `injective_and_bijective_colimit_post_sheafSections` | Sections over U of a filtered colimit of sheaves of sets. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 VI 1.23 | `injective_and_bijective_colimit_post_sheafSections` | (i) qc ⇒ inj |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/QuasiCompact/ObjectsAndColimits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 131 declarations of the source file 40 are kept. The 91 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 13 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 3 others belong to declarations left out.
