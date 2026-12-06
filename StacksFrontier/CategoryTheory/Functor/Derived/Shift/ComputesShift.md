# Shift invariance of objects computing the right derived functor

Module `StacksFrontier.CategoryTheory.Functor.Derived.Shift.ComputesShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The results are stated for the data `sit` of a `Stacks.DerivedFunctor.Shift.Situation`: an exact functor `F` between pretriangulated categories and a saturated multiplicative system `S` compatible with the triangulated structure and stable under the shift. `computesRightDerived_shift_iff`: an object `X` computes the right derived functor if and only if `X⟦n⟧` does, for any integer `n` (Tag 05SY, part (1)). Shifting induces an equivalence of the right-fraction index categories (`rightShiftEquiv`) because `S` is compatible with shifts; saturation is used for the inverse direction. The fraction diagrams correspond via the shift comparison of `F` (`rightDiagramShiftIso`), and the identity index corresponds to the identity index (`rightShiftEquivInverseIdIso`). Thus essential constancy and invertibility of the canonical map transport across the equivalence. The reverse implication shifts back by `-n` and uses `computesRightDerived_of_iso`, invariance under isomorphism of objects.

The module docstring also announces the corresponding statement for left derived functors; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05SY](https://stacks.math.columbia.edu/tag/05SY) | `computesRightDerived_shift_iff` | (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Functor/Derived/Shift/ComputesShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 14 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
