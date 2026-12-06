# The soberification of a topological space

Module `StacksFrontier.Topology.Sober.Soberification`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space. The structure `Soberification X` has as points the irreducible closed subsets Z of X (fields `carrier`, `isIrreducible'`, `isClosed'`, with `ext`, `isIrreducible_carrier`, `isClosed_carrier` and `nonempty_carrier`).

## Main definitions and results

- `openOf U` is the set of points Z with Z ∩ U nonempty. `notMem_openOf_iff` and `compl_openOf`: Z lies outside `openOf U` exactly when Z ⊆ X ∖ U. `openOf_univ`, `openOf_iUnion` (for any family of subsets) and `openOf_inter` (for two open subsets, using irreducibility of Z) give the behaviour under unions and intersections.
- The instance `topologicalSpace` declares open exactly the sets `openOf U` with U open in X, and `isOpen_openOf` records that these are open.
- `c x` is the point closure {x}, with `c_carrier`. `c_mem_openOf`, `c_preimage_openOf` (c⁻¹(`openOf U`) = U for U open) and `c_mem_openOf_iff`; hence `continuous_c`.
- `closure_singleton`: the closure of a point Z is the set of points W with W ⊆ Z. `isIrreducible_compl_of_isIrreducible_compl_openOf`: if the complement of `openOf U` is irreducible, so is X ∖ U (for U open).
- The instances `quasiSober` and `t0Space`: `Soberification X` is quasi-sober (the closed irreducible complement of `openOf U` has generic point X ∖ U) and T₀ (inseparable points have the same closure, hence the same carrier), so it is sober.
- `openEquiv` is the bijection between the opens of `Soberification X` and those of X, V ↦ c⁻¹(V), with inverse U ↦ `openOf U` (`openEquiv_apply`, `openEquiv_symm_apply`). `openEquiv_inf`: it preserves binary intersections.

## Watch for

The module docstring also announces the universal property of c among continuous maps to sober spaces, the image c(X) with its universal property among Kolmogorov spaces, a packaged existence statement, and compatibility of `openEquiv` with the whole space and arbitrary unions; none of these is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 4.2.1 | `Soberification` |  |
| SGA | 4 IV 7.1 | `Soberification` | partial |
| SGA | 4 IV 4.2.1 | `openOf` |  |
| SGA | 4 IV 4.2.1 | `topologicalSpace` |  |
| SGA | 4 IV 4.2.1 | `isOpen_openOf` | U′ is open |
| SGA | 4 IV 4.2.1 | `c` |  |
| SGA | 4 IV 4.2.1 | `c_preimage_openOf` | φ⁻¹(U′) = U |
| SGA | 4 IV 4.2.1 | `continuous_c` | continuity of φ |
| SGA | 4 IV 4.2.1 | `quasiSober` | partial |
| SGA | 4 IV 4.2.1 | `t0Space` | partial |
| SGA | 4 IV 4.2.1 | `openEquiv` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sober/Soberification.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 57 declarations of the source file 32 are kept. The 25 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 6 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 11 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 6 others belong to declarations left out.
