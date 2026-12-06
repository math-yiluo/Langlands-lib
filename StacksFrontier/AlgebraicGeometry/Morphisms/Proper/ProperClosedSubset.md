# Properness of a closed subset is independent of scheme structure

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Proper.ProperClosedSubset`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : X ⟶ S` locally of finite type, `IsProperOver f Z` says that the closed subset Z of X is proper over S: the closed subscheme defined by the vanishing ideal of Z is proper over S. `isProperOver_iff_exists_isProper` shows this is equivalent to properness of some closed subscheme with support Z, and `exists_isProper_iff_forall_isProper` that then every closed subscheme with support Z is proper.

The reduced induced closed subscheme is a closed subscheme of any such structure, so its properness follows from that of the structure. For the other direction, its inclusion into another such structure is surjective and universally closed; universal closedness and, by descent of separatedness along that inclusion, separatedness pass to the larger structure, which is locally of finite type over S. Thus the properness condition depends only on the closed subset.

The module docstring also announces results on smaller closed subsets, finite unions, base change and images; they are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0CYM](https://stacks.math.columbia.edu/tag/0CYM) | `IsProperOver` |  |
| [0CYL](https://stacks.math.columbia.edu/tag/0CYL) | `isProperOver_iff_exists_isProper` | parts (1) and (2) |
| [0CYL](https://stacks.math.columbia.edu/tag/0CYL) | `exists_isProper_iff_forall_isProper` | parts (2) and (3) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 5.4.10 | `isProperOver_iff_exists_isProper` | indep. of subscheme |
| EGA | II 5.4.10 | `exists_isProper_iff_forall_isProper` | indep. of subscheme |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Proper/ProperClosedSubset.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 6 are kept. The 9 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Hom.closedImage`, `AlgebraicGeometry.exists_isProperOver_of_eventually_empty`, `AlgebraicGeometry.isProperOver_bot`, `AlgebraicGeometry.isProperOver_closedImage`, `AlgebraicGeometry.isProperOver_iSup`, `AlgebraicGeometry.isProperOver_of_le`, `AlgebraicGeometry.isProperOver_preimage_baseChange`, `AlgebraicGeometry.isProperOver_preimage_of_iso`, `AlgebraicGeometry.isProperOver_sup`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
