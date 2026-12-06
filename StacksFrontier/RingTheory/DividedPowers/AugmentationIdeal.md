# Augmentation of the divided power algebra

Module `StacksFrontier.RingTheory.DividedPowers.AugmentationIdeal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R and an R-module M, `DividedPowerAlgebra.augmentation R M : Γ_R(M) →ₐ[R] R` is the augmentation of the divided power algebra, obtained from the universal property (`lift`) applied to the zero map M → R and the divided powers `dividedPowersBot R` on the zero ideal. By `DividedPowerAlgebra.augmentation_dp` it sends `dp R n m` to 1 if n = 0 and to 0 otherwise; the proof is `lift_apply_dp` together with the values of the divided powers on the zero ideal.

The module docstring also describes the augmentation ideal, divided powers on it, and the linear independence of divided power monomials; the file does not contain these results.

Stacks Project, Tag 07H5.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/AugmentationIdeal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 2 are kept. The 28 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
