# Sections of equalizers and local images of families

Module `StacksFrontier.CategoryTheory.Sites.Topos.TypeSheafSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For two maps f, g : A → B of sheaves of types, `equalizerSectionsEquiv` identifies the sections of `equalizer f g` over X with {a ∈ A(X) : f_X(a) = g_X(a)}. Evaluation preserves equalizers; the equivalence uses the equalizer inclusion and commutes with restriction (`equalizerSectionsEquiv_naturality`).

Given sheafification of presheaves of types, a family ψᵢ : Aᵢ → B with an existing coproduct and epic coproduct arrow is jointly locally surjective (`exists_covering_of_epi_sigmaDesc`). Indeed, the sheafification of the presheaf union of the ranges is a subsheaf through which the coproduct arrow factors. Its inclusion is both monic and epic, so it equals B (`sheafify_iSup_range_eq_top`). Thus for each b ∈ B(X) the sieve where the restrictions of b lie in some ψᵢ-image is covering. The choice of index is local.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 IV 4.4.3 | `exists_covering_of_epi_sigmaDesc` | (i) ⇒ (iii) |
| SGA | 3 VIB 10.15 | `exists_covering_of_epi_sigmaDesc` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Topos/TypeSheafSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
