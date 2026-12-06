# Depth and the dualizing module of a Cohen–Macaulay local ring

Module `StacksFrontier.RingTheory.Dualizing.CohenMacaulayRings`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a Noetherian local ring and `K` a normalized dualizing complex in `D(A)`, with modules in the universe of `A`. `localRingDimension A` is the Krull dimension as a natural number, `dualizingModule K` is the cohomology `H^{−dim A}(K)`, and `IsCohomologicallyConcentratedInOneDegree K` says that all cohomology of `K` vanishes outside one degree.

`depth_eq_least_nonzero_homology` shows that the depth of `A` is the least `δ ≥ 0` with `H^{−δ}(K) ≠ 0`. The proof specializes the Ext description of depth to the regular module, whose Ext into `K` is the cohomology of `K`.

`isCohenMacaulay_tfae_dualizingComplex` proves the equivalence of three conditions: `A` is Cohen–Macaulay; `K` is cohomologically concentrated in one degree; `K` is isomorphic to `dualizingModule K` placed in degree `−dim A`. Both directions go through the Ext concentration criterion applied to `A`. In the Cohen–Macaulay case, `dualizingModule_isMaximalCohenMacaulay` shows that the dualizing module is maximal Cohen–Macaulay: it is identified with the image of `A` under the Ext duality `cohenMacaulayExtDuality` on Cohen–Macaulay modules of depth `dim A`, which therefore has depth `dim A`.

The module docstring also announces that the Cohen–Macaulay locus of a finite module is open and dense in its support; those results are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AWR](https://stacks.math.columbia.edu/tag/0AWR) | `depth_eq_least_nonzero_homology` |  |
| [0AWS](https://stacks.math.columbia.edu/tag/0AWS) | `isCohenMacaulay_tfae_dualizingComplex` | equivalent conditions (1)--(3) |
| [0AWS](https://stacks.math.columbia.edu/tag/0AWS) | `dualizingModule_isMaximalCohenMacaulay` | the dualizing module is maximal Cohen--Macaulay |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/CohenMacaulayRings.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 49 declarations of the source file 31 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
