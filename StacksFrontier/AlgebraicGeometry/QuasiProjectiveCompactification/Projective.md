# Projective compactification over a quasi-compact quasi-separated base

Module `StacksFrontier.AlgebraicGeometry.QuasiProjectiveCompactification.Projective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If `f : X ⟶ S` is quasi-projective in the sense of `StacksIsQuasiProjective`, and `S` is quasi-compact and quasi-separated, `exists_isOpenImmersion_isProjective_of_qcqs` factors `f` as an open immersion into a scheme projective over `S` (Stacks Project, Tag 07RM). Projectivity of the second map means a closed immersion into the projective bundle of a finite type quasi-coherent module, not necessarily into projective space over `S`.

For the initial immersion, `exists_isImmersion_isProjective_of_qcqs` uses a common tensor power of a relatively ample invertible module over a finite affine cover. Using the associated graded direct image and finitely many local sections, it constructs a finite type quasi-coherent module whose projective bundle admits the immersion over `S`. This gives `immersionIntoProjective_isProjective`; the lemma `isQuasiProjective_hProjective` transports the quasi-projectivity hypothesis to the form used in this step by identifying the relative ampleness predicates.

The compactification criterion factors the immersion as open then closed: its quasi-compactness comes from separatedness of the projective target over `S` (`isSeparated_of_isProjective`) and quasi-compactness of `f`. The second factor is projective by `isProjective_comp_of_isClosedImmersion`, which composes the closed immersion with the given projective embedding.

The module docstring also announces the affine case as a corollary and a factorisation of H-quasi-projective morphisms over an arbitrary base; these results are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07RM](https://stacks.math.columbia.edu/tag/07RM) | `exists_isOpenImmersion_isProjective_of_qcqs` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 5.5.5 | `isProjective_comp_of_isClosedImmersion` | (ii) |
| EGA | II 5.3.2 | `exists_isImmersion_isProjective_of_qcqs` | (a) ⇒ (b) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiProjectiveCompactification/Projective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 6 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.QuasiProjectiveCompactification.exists_isOpenImmersion_isProjective_of_isAffine`, `Stacks.QuasiProjectiveCompactification.exists_isOpenImmersion_isProjective_of_isHQuasiProjective`, `Stacks.QuasiProjectiveCompactification.isProjectiveMorphism_of_isHProjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
