# Affineness of nonvanishing opens of invertible sections

Module `StacksFrontier.AlgebraicGeometry.AffineNonvanishing.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module L on an affine scheme and a section s, `isAffineOpen_nonvanishingOpen_of_isAffine` proves that `X_s` is affine. Over `Spec R`, the module of sections of L is finite projective. A finite dual basis gives scalar evaluations of s whose basic opens lie in `X_s`; on `X_s` these functions generate the unit ideal. The principal-open criterion gives affineness (`isAffineOpen_nonvanishingOpen_spec`).

The identity `preimage_nonvanishingOpen` compares a section's nonvanishing open with that of its pullback. Applying the affine result to an affine open `U ⊆ X` gives `isAffineOpen_inf_nonvanishingOpen`, the affineness of `U ∩ X_s`. The theorem does not assert `X_s` affine on an arbitrary nonaffine X.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01PV](https://stacks.math.columbia.edu/tag/01PV) | `isAffineOpen_inf_nonvanishingOpen` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.6.13.1 | `preimage_nonvanishingOpen` |  |
| EGA | II 5.5.8 | `isAffineOpen_inf_nonvanishingOpen` |  |
| SGA | 6 II 2.2.3.1 | `isAffineOpen_inf_nonvanishingOpen` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineNonvanishing/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
