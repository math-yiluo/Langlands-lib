# Mittag-Leffler completion from projective reduction

Module `StacksFrontier.RingTheory.Flat.ProjectiveQuotientAdicCompletion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If `R` is Noetherian and `I`-adically complete, `AdicCompletion.isMittagLeffler_of_projective_quotient_smul_top` states that the `I`-adic completion of a flat `R`-module `M` is Mittag-Leffler (`IsMittagLeffler`) when `M ⧸ I • ⊤` is projective over `R ⧸ I`.

`AdicCompletion.freeCover` is the surjection `(M →₀ R) →ₗ[R] M` sending the basis vector at `m` to `m` (`AdicCompletion.freeCover_surjective`). The completed sequence `0 → K^∧ → (M →₀ R)^∧ → M^∧ → 0` splits, so `M^∧` is a direct summand of the completed free module, which is Mittag-Leffler; the property passes to direct summands.

The module docstring also announces that the completion is flat; that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05DK](https://stacks.math.columbia.edu/tag/05DK) | `isMittagLeffler_of_projective_quotient_smul_top` | the Mittag-Leffler property; `M/IM` is `M ⧸ I • ⊤`, and Mittag-Leffler is `IsMittagLeffler`, condition (1) of 059E, as in 059N and 05DJ. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/ProjectiveQuotientAdicCompletion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `AdicCompletion.flat_of_projective_quotient_smul_top`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
