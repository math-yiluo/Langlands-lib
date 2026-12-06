# Exactness of lower shriek for abelian sheaves

Module `StacksFrontier.CategoryTheory.Sites.Cocontinuous.LowerShriekExactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `u : C ⥤ D` be a continuous functor of sites, where `C` has pullbacks and equalizers and `u` preserves them. Assuming pointwise left Kan extensions along `u.op` of abelian presheaves and sheafification on the target site, lower shriek on abelian sheaves preserves finite limits (`gShriek_preservesFiniteLimits`). Lower shriek is restriction to presheaves, left Kan extension along `u.op` and sheafification. The left Kan extension is computed pointwise by colimits over categories of structured arrows, in which spans are completed to commutative squares and parallel pairs are coequalized; the shape criterion `hasExactColimitsOfShape_of_span_and_coequalizer` makes such colimits exact in an abelian category satisfying AB5. The proof first passes to abelian groups of a larger universe, where these colimits exist, and comes back because lifting the universe reflects finite limits. Sheafification preserves finite limits.

Finite colimit preservation (`gShriek_preservesFiniteColimits`) follows separately because lower shriek is a left adjoint. That statement allows general coefficient categories with the required Kan extensions and weak sheafification.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [04BH](https://stacks.math.columbia.edu/tag/04BH) | `gShriek_preservesFiniteLimits` | preservation of finite limits |
| [04BH](https://stacks.math.columbia.edu/tag/04BH) | `gShriek_preservesFiniteColimits` | preservation of finite colimits |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 I 2.10 | `preservesFiniteLimits_lan_ab` | special case |
| SGA | 4 III 1.3 | `gShriek_preservesFiniteLimits` | 5), Ab-valued |
| SGA | 4 III 1.3 | `gShriek_preservesFiniteColimits` | 4), finite colimits |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cocontinuous/LowerShriekExactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
