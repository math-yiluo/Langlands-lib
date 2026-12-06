# Comparison of coherent tensor-power multiplication

Module `StacksFrontier.AlgebraicGeometry.GradedSectionRing.CoherentNormalisation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module L on a ringed site with additive weak sheafification and locally bijective weak equivalences, `tensorSheafPowerMulIso_eq_coherentMulIso` identifies two multiplications `L^(⊗a) ⊗ L^(⊗b) ≅ L^(⊗(a + b))` for `a, b ∈ ℕ`: the power-system multiplication `tensorSheafPowerMulIso` and the coherent multiplication `Stacks.SheafOfModules.TensorPower.coherentMulIso` of Tag 01CU. The identity `tensorSheafPowerMulIso_hom` writes the multiplication for the tensor product sheaf as the monoidal one precomposed with the comparison of the two tensor products. Multiplication on the right by the zeroth power is the right unit constraint of the tensor product sheaf (`tensorSheafPowerMulIso_zero_right`); multiplication on the right by the first power is the successor map after identifying degree one with L (`tensorSheafPowerMulIso_one_right`, from `mulIso_one_hom` for an arbitrary power system), and the two developments of the successor map agree (`tensorPowerSuccIso_eq_tensorPowerSuccIso`). Associativity (`tensorSheafPowerMulIso_assoc`) and induction on b reduce equality to these two cases. The comparison here uses nonnegative exponents even though the coherent system is integer-indexed. The two definitional identifications that the module docstring lists beside the degree `(a, 1)` normalisation are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GradedSectionRing/CoherentNormalisation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 11 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.Invertible.tensorPowerOneIso_eq_tensorProductLeftUnitor`, `Stacks.SheafOfModules.Invertible.tensorPowerSuccIso_zero`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
