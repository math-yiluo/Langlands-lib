# Flat change of scalars for Koszul homology

Module `StacksFrontier.RingTheory.Koszul.FlatBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite sequence f in a commutative ring R and an R-module M, the Koszul complex with coefficients in M can be extended to an R-algebra S. When S is flat, its homology is the scalar extension of the original homology.

## Complexes and homology

- `KoszulC.koszulComplexBaseChange` tensors each term and differential of the coefficient complex with S over R. The map `KoszulC.extBaseChange` sends exterior generators from Rʳ to their coordinatewise images in Sʳ.
- `KoszulC.koszulComplex_baseChange_chainComm` gives degreewise S-linear equivalences intertwining the differentials of the termwise base change and the Koszul complex of the image of f with coefficients in S ⊗[R] M. This comparison holds for any commutative R-algebra S.
- With S flat over R, `KoszulC.homology_baseChange_linearEquiv` identifies degree-i homology of the image sequence with coefficients in S ⊗[R] M with S tensored over R with degree-i homology of f with coefficients in M.

## Regularity

`KoszulC.homology_isZero_baseChange` carries vanishing across flat base change. Its cases in degree one and all positive degrees give `KoszulC.isH1Regular_baseChange` and `KoszulC.isKoszulRegular_baseChange`, respectively.

Exterior bases give the degreewise comparisons, and compatibility with contraction gives the commuting squares. Flatness then preserves the exact sequences expressing cycles and boundaries, so the comparison passes to homology.

The ring, algebra and coefficient module may live in separate universes. The homology comparison is existence of an S-linear equivalence of the modules, which can be objects of different universes of `ModuleCat S`.

The module docstring also lists a transport of weak regularity along a ring isomorphism, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [062H](https://stacks.math.columbia.edu/tag/062H) | `isH1Regular_baseChange` | (1) |
| [062H](https://stacks.math.columbia.edu/tag/062H) | `isKoszulRegular_baseChange` | (2) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 1.1.2 | `koszulComplexBaseChange` | more general |
| SGA | 6 VII 1.2 | `koszulComplexBaseChange` |  |
| SGA | 6 VII 1.2 | `koszulComplex_baseChange_chainComm` | partial |
| SGA | 6 VII 1.2 | `koszulComplex_baseChange_pillarA` | partial |
| SGA | 6 VII 1.5 | `isKoszulRegular_baseChange` | special case |
| SGA | 6 VIII 1.3 | `isKoszulRegular_baseChange` | VII 1.5, special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Koszul/FlatBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 26 are kept. The 1 left out are not needed by the results for which the extract is made: `Koszul.isWeaklyRegular_ringEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
