# Punctured spectrum in the divisors namespace

Module `StacksFrontier.RingTheory.LocalCohomology.Deps.PuncturedSpectrumAffine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file declares nothing. It consists of the command `export Stacks (puncturedSpectrum)` in the namespace `Stacks.Divisors`, so that `Stacks.Divisors.puncturedSpectrum` names `Stacks.puncturedSpectrum` of `StacksFrontier.AlgebraicGeometry.MoreMorphisms.PuncturedSpectrum.Defs`: for a commutative local ring A, the open subset of Spec A complementary to the closed point. The module docstring announces that the punctured spectrum is affine when dim A ≤ 1 (one implication of Stacks Tag 0BCR); that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BLF](https://stacks.math.columbia.edu/tag/0BLF) | `Stacks.puncturedSpectrum` | the punctured spectra |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/Deps/PuncturedSpectrumAffine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 0 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Divisors.exists_mem_maximalIdeal_notMem_minimalPrimes`, `Stacks.Divisors.exists_puncturedSpectrum_eq_basicOpen`, `Stacks.Divisors.isAffineOpen_puncturedSpectrum_of_krullDimLE_one`, `Stacks.Divisors.maximalIdeal_not_le_minimalPrimes_of_not_krullDimLE_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
