# Induction on quasi-compact opens of a scheme

Module `StacksFrontier.AlgebraicGeometry.CompactOpenInduction.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `P` be a property of opens of a quasi-separated scheme. Assume `P` holds on affine opens, and that `P(U)`, `P(V)` and `P(U ∩ V)` imply `P(U ∪ V)` when `U` is quasi-compact and `V` affine. Then `of_isCompact` proves `P` for every quasi-compact open (Tag 08DR).

The affine step `of_iSup_basicOpen` proves `P` on a finite union of basic opens inside a fixed affine: intersecting that union with one more basic open replaces its defining sections by products, allowing the induction hypothesis on the smaller family. Every quasi-compact open contained in an affine is such a finite union, giving `of_le_isAffineOpen`. In the general induction, quasi-separatedness makes the intersection of the current quasi-compact open with the new affine quasi-compact, so this affine step supplies the needed intersection hypothesis.

`top` states the conclusion on a quasi-compact quasi-separated scheme. `top_of_qcqs_over_affine` applies it to the source of a quasi-compact quasi-separated morphism to an affine scheme.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08DR](https://stacks.math.columbia.edu/tag/08DR) | `of_isCompact` | induction on quasi-compact opens |
| [08DR](https://stacks.math.columbia.edu/tag/08DR) | `top` | induction on quasi-compact opens |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CompactOpenInduction/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
