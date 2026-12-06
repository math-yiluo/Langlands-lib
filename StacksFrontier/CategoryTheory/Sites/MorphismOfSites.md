# Exact inverse image for a morphism of sites

Module `StacksFrontier.CategoryTheory.Sites.MorphismOfSites`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For small categories C, D in one universe, a continuous functor u:C→D (Mathlib's `IsContinuous`) induces restriction Sh(D)→Sh(C) and its left adjoint on sheaves of sets. The property `IsMorphismOfSites` requires u to be continuous and this left adjoint to preserve finite limits and finite colimits. Preservation of finite colimits is automatic for a left adjoint (`preservesFiniteColimits_sheafPullback`), so the theorem `isMorphismOfSites_iff_preservesFiniteLimits` reduces the condition, for continuous u, to finite limits.

The file also proves (`isContinuous_id_of_le`) that for J ≤ K the identity functor is continuous from J to K, so that sheaves for the finer topology K are sheaves for the coarser one J. The module docstring also announces composition of morphisms of sites and the image of a presieve under a composite functor, which are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 4.9.1 | `IsMorphismOfSites` |  |
| SGA | 4 IV 4.9 | `preservesFiniteColimits_sheafPullback` | morphism of sites def |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/MorphismOfSites.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 9 are kept. The 4 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.IsMorphismOfSites.comp`, `CategoryTheory.Functor.sheafPullbackComp`, `CategoryTheory.Presieve.map_comp`, `CategoryTheory.Presieve.map_map_eq_map_comp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
