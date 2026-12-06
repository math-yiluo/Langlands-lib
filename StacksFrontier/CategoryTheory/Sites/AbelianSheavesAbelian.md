# Local lifting in an exact sequence of abelian sheaves

Module `StacksFrontier.CategoryTheory.Sites.AbelianSheavesAbelian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Assume abelian presheaves on the site admit sheafification, the topology's weak equivalences are the locally bijective morphisms, and sheaves stay sheaves under the forgetful functor. For an exact short complex of abelian sheaves, a section of the middle term killed by the second map is locally in the image of the first map: its image sieve is a covering sieve (`Stacks.AbelianSheaves.imageSieve_mem_of_exact`). Evaluation preserves kernels, so the section first lifts to the sheaf of cycles. Exactness makes the map from the first term to the cycles epimorphic, hence locally surjective. The abelian category structure is Mathlib's `CategoryTheory.sheafIsAbelian`, used here rather than proved as a new declaration.

The module docstring also announces explicit descriptions of kernels, cokernels, monomorphisms, epimorphisms and exactness of abelian sheaves; only the one implication above is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03CN](https://stacks.math.columbia.edu/tag/03CN) | `CategoryTheory.sheafIsAbelian` | (1) The category of abelian sheaves on a site is abelian. Mathlib proves this for sheaves valued in any abelian category admitting sheafification, by transfer along the sheafification adjunction, which is the argument of 03CN (1). |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 II 6.7 | `CategoryTheory.sheafIsAbelian` | special case |
| SGA | 4 IV 11.1.2 | `CategoryTheory.sheafIsAbelian` | special case |
| SGA | 4½ Arcata 1.6.3 | `CategoryTheory.sheafIsAbelian` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/AbelianSheavesAbelian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 3 are kept. The 20 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
