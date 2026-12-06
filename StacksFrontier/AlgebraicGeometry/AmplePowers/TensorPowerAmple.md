# Positive powers of ample invertible modules

Module `StacksFrontier.AlgebraicGeometry.AmplePowers.TensorPowerAmple`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ample invertible `𝒪_X`-module `L` and a natural number `d ≥ 1`, `isAmple_tensorPowModule_of_isAmple` proves that `L^⊗d` is ample (Tag 01PT, one direction), for the library's `Stacks.Ample.IsAmple` and its integer tensor powers `tensorPowModule`. Around each point choose a section `s` of `L^⊗m` with affine nonvanishing locus `X_s`. Raise it to the `d`-th power without changing that locus, and use `(L^⊗d)^⊗m ≅ L^⊗(dm)` to view it as a section of a positive power of `L^⊗d`. Quasi-compactness is unchanged. The module docstring also announces the equivalence; it is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.5.6 | `isAmple_tensorPowModule_of_isAmple` | (i) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmplePowers/TensorPowerAmple.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AmplePowers.isAmple_tensorPowModule_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
