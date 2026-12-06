# A common-degree cover makes the divisible twists invertible

Module `StacksFrontier.AlgebraicGeometry.CommonDegreeTwist.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `𝒜` be a grading of a commutative ring `A` and `Y` an open of `Proj 𝒜` with a finite cover by standard opens `D₊(f)`, every `f` homogeneous of one common degree `d` (bundled as `AlgebraicGeometry.Proj.CommonDegreeCover`, defined in another file). Then `Y` lies in the invertible locus `W_d`, and `𝒪(dn)` restricted to `Y` is invertible for every integer `n`.

- `le_whereInvertible`: `Y ≤ whereInvertible 𝒜 d` for the degree `d` of the cover.
- `isInvertible_restrict_twistingSheaf_mul_degree`: for every `n : ℤ`, the pullback of `𝒪(dn)` to `Y` is invertible.

By a result of another file, `W_d` is the union of the `D₊(fg)` with `f`, `g` homogeneous and `deg f = deg g + d`; each `D₊(f)` of the cover is one of these, with `g = 1`. Invertibility follows from a characterization of the opens inside `W_d`.

## Watch for

Positivity of `d`, carried in the cover, is not used here.

## References

Tag 01MW (items (1) and (2)) and Tag 01MU. The table of references below gives a place in EGA.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.5.8 | `isInvertible_restrict_twistingSheaf_mul_degree` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CommonDegreeTwist/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
