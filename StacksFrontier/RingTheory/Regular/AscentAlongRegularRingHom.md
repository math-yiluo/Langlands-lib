# Reducedness and normality along regular maps

Module `StacksFrontier.RingTheory.Regular.AscentAlongRegularRingHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A regular ring map from a reduced Noetherian ring R has reduced target, without a Noetherianity assumption on the target itself. Flatness and reducedness at the minimal-prime fibres suffice; geometric regularity gives regular, hence reduced, fibre rings.

If R and S are Noetherian, S is flat over R, R is normal, and all residue-field fibres are geometrically regular, the target S is normal. The proof reduces to flat ascent of normality using normality of regular fibres. A separate lemma, `depth_eq_ringKrullDim_of_isRegularLocalRing`, shows that the depth of a regular local ring, viewed as a module over itself at its maximal ideal, equals its Krull dimension. The module docstring also announces ascent of regularity and of the Cohen–Macaulay property; those results are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07QK](https://stacks.math.columbia.edu/tag/07QK) | `isReduced_of_isRegularRingHom` |  |
| [0BFK](https://stacks.math.columbia.edu/tag/0BFK) | `isNormalRing_of_flat_of_isGeometricallyRegular_fiber` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 6.5.4 | `isNormalRing_of_flat_of_isGeometricallyRegular_fiber` | (ii), regular fibres |
| SGA | 2 IV 5.3 | `depth_eq_ringKrullDim_of_isRegularLocalRing` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Regular/AscentAlongRegularRingHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 5 are kept. The 4 left out are not needed by the results for which the extract is made: `depth_le_ringKrullDim`, `isCohenMacaulayRing_of_isRegularRingHom`, `isRegularRing_of_isRegularRingHom`, `localRingDepth_eq_moduleDepth`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
