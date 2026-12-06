# Completeness detected on a quotient

Module `StacksFrontier.RingTheory.AdicCompletion.Quotient`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Noetherian ring A that is I-adically complete, `IsAdicComplete.of_quotient` says that J-adic completeness of A/I implies J-adic completeness of A. The quotient hypothesis uses the action of J from A, equivalently its image ideal on A/I. `Stacks.AdicCompletion.QuotientDescent.solution` is the same statement.

The proof lifts the Jacobson-radical condition from the quotient, so that I and J both lie in the Jacobson radical; Krull's intersection theorem then makes A J-adically separated and its J-adic completion Â I-adically separated. Exactness of J-adic completion on 0 → I → A → A/I → 0, precompleteness of A/I and `Stacks.AdicCompletion.QuotientDescent.map_subtype_mem_smul_top` (the completion of the finitely generated ideal I lands in IÂ) make A map onto Â/IÂ, and Nakayama's lemma makes A → Â surjective, which is J-adic precompleteness. The proof does not pass through the (I + J)-adic completion that the second module docstring describes.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0DYC](https://stacks.math.columbia.edu/tag/0DYC) | `IsAdicComplete.of_quotient` | The hypothesis on `A/I` is stated along the ideal `J` of the base ring `A`, Mathlib's normal form via `IsAdicComplete.map_algebraMap_iff`. See the module docstring. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/AdicCompletion/Quotient.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
