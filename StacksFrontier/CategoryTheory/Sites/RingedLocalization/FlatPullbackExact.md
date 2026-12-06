# Left exact extension of scalars along a flat sheaf map

Module `StacksFrontier.CategoryTheory.Sites.RingedLocalization.FlatPullbackExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of sheaves of commutative rings whose universe-lifted target module is flat in the sense of `IsFlatMapULift`, `extendScalars_preservesFiniteLimits` proves that extension of scalars on module sheaves preserves finite limits, for a site with weak sheafification of abelian sheaves at the sections universe and `J.WEqualsLocallyBijective AddCommGrpCat`. The proof compares the lifted extension-of-scalars functor with tensoring by the lifted target ring, using the pointwise tensor comparison and preservation of sheafification by the universe lift. Flatness gives left exactness in the lifted category, and the comparison reflects the finite-limit statement back. The module docstring announces the exactness of pullback along a flat morphism of ringed topoi (Stacks 04JC) as a main result; that theorem is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 13.7 | `extendScalars_preservesFiniteLimits` | special case |
| SGA | 4 V 1.7.2 | `extendScalars_preservesFiniteLimits` | (i) ⇒ (ii) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/RingedLocalization/FlatPullbackExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 9 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Sheaves.RingedToposModules.preservesFiniteLimits_comp_of`, `Stacks.Sheaves.RingedToposModules.pullbackModules_exact_of_isFlatMap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
