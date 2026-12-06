# Smooth schemes over a field are regular

Module `StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isRegular_of_smooth_over_field`: if `f : X ⟶ Spec k` is smooth, X is regular in the sense of `StacksIsRegular`: every point lies in an affine open U with Γ(X, U) a regular ring. On each affine open the ring of sections is smooth over Γ(Spec k, ⊤), which is a field and hence regular, and a smooth algebra over a regular ring is regular.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [056S](https://stacks.math.columbia.edu/tag/056S) | `isRegular_of_smooth_over_field` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 17.15.2 | `isRegular_of_smooth_over_field` | smooth ⇒ regular |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Smooth/Regular.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
