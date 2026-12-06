# Sections of direct sums of module sheaves

Module `StacksFrontier.CategoryTheory.Sites.QuasiCompact.ModuleSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings `R` on a site and a quasi-compact object W, the sections functor at W from sheaves of `R`-modules to abelian groups commutes with arbitrary direct sums, as stated by `sheafOfModules_sections_preserves_coproducts`. A section of the sheaf coproduct locally belongs to a finite subsum: the local closure of the finite-support sections contains every coproduct injection and hence is the whole coproduct.

Quasi-compactness reduces these local finite subsums to one common finite subsum. The projector onto it fixes the section because it fixes the section locally and the sheaf is separated. The component projections then exhibit the sections of the coproduct as the direct sum of the sections of its factors.

Watch for: the module docstring also asserts that sections of sheaves of sets over a quasi-compact object commute with filtered colimits with injective transition maps; that statement is not proved in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0935](https://stacks.math.columbia.edu/tag/0935) | `sheafOfModules_sections_preserves_coproducts` | part (2), as stated: for a sheaf of rings, the sections functor at a quasi-compact   object, from sheaves of modules to abelian groups, commutes with direct sums over an arbitrary   index type |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 16.8.11 | `sheafOfModules_sections_preserves_coproducts` | (i), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/QuasiCompact/ModuleSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
