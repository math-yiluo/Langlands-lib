# Nonemptiness of the punctured spectrum

Module `StacksFrontier.RingTheory.LocalCohomology.Deps.PuncturedSpectrumNonempty`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative local ring `A`, `Stacks.Divisors.nonempty_puncturedSpectrum_iff_one_le_ringKrullDim` shows that the punctured spectrum `Stacks.Divisors.puncturedSpectrum A`, the open subscheme `Spec A ∖ {𝔪}`, is nonempty exactly when `1 ≤ ringKrullDim A`. The two halves are stated separately. `one_le_ringKrullDim_of_ne_maximalIdeal`: a prime `p ≠ 𝔪` lies strictly below `𝔪`, so `𝔪` has height at least one, and the height of `𝔪` is `dim A`. `exists_isPrime_ne_maximalIdeal_of_one_le_ringKrullDim`: if `1 ≤ dim A`, then `𝔪` has positive height, so it is not a minimal prime, and a minimal prime below it is a prime other than `𝔪`. No Noetherian hypothesis is needed.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 7.1.5 | `exists_isPrime_ne_maximalIdeal_of_one_le_ringKrullDim` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/Deps/PuncturedSpectrumNonempty.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Divisors.mem_puncturedSpectrum_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
