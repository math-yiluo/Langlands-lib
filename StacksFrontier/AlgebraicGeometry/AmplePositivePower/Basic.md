# Positive powers of an ample invertible module

Module `StacksFrontier.AlgebraicGeometry.AmplePositivePower.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a scheme, `L` an ample invertible `𝒪_X`-module, and `d ≥ 1` a natural number. `Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple` proves `L^(⊗d)` ample. At each point choose an affine nonvanishing open of a section of `L^(⊗n)` with `n > 0`, as supplied by ampleness. The proof replaces its section by one of degree `nd` with the same nonvanishing locus and transports that section along `(L^(⊗d))^(⊗n) ≅ L^(⊗nd)`. The same affine opens then witness ampleness of the positive power. The module docstring also announces the converse; it is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.5.6 | `isAmple_tensorPowModule_of_isAmple` | (i) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmplePositivePower/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AmplePositivePower.isAmple_iff_isAmple_tensorPowModule`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
