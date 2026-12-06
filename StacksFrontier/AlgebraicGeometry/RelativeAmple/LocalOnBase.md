# Checking relative ampleness on an affine open cover

Module `StacksFrontier.AlgebraicGeometry.RelativeAmple.LocalOnBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact morphism f : X → S and an invertible L, `isRelativelyAmple_of_forall_exists_isAmple` proves relative ampleness if every point of S has an affine neighbourhood on whose preimage L is ample (Tag 01VJ, (3) ⇒ (1)). It tests ampleness over an arbitrary affine open W of S, refining W by basic opens contained in the given neighbourhoods.

The file proves a basic-open ampleness gluing lemma on a quasi-compact open (`isAmple_of_basicOpen_cover`), assuming ampleness on the cover members and their pairwise intersections. Local sections of positive powers with affine nonvanishing opens are extended after multiplying by a sufficiently high power of the function defining the basic open. The nonvanishing comparisons track restriction and multiplication by functions, so the extended section gives an affine nonvanishing neighbourhood also in the whole open. Quasi-separatedness needed for extension is obtained by an affine-cover argument, using quasi-separatedness of schemes carrying ample invertible modules.

`relativeAmpleLocalOnBase` packages the resulting sufficient criterion. The theorem assumes quasi-compactness of f explicitly. The module docstring also announces the converse, (1) ⇒ (3), and the resulting equivalence; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01VJ](https://stacks.math.columbia.edu/tag/01VJ) | `isRelativelyAmple_of_forall_exists_isAmple` | (3) implies (1): relative ampleness may be checked on an affine open covering |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.6.4 | `isRelativelyAmple_of_forall_exists_isAmple` | Sufficiency |
| EGA | II 8.10.6 | `isRelativelyAmple_of_forall_exists_isAmple` | partial |
| EGA | II 4.6.4 | `relativeAmpleLocalOnBase` | Sufficiency |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeAmple/LocalOnBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 11 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.RelativeAmpleLocalOnBase.exists_affine_isAmple_cover_of_isRelativelyAmple`, `Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_iff_exists_affine_isAmple_cover`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
