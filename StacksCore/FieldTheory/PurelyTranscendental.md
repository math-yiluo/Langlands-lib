# Purely transcendental extensions

Module `StacksCore.FieldTheory.PurelyTranscendental`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field extension `K/k`, `PurelyTranscendental k K` means there is an algebraically independent set `s ⊆ K` whose adjunction to `k` generates `K`. An algebraically independent family with generating range gives such a set by `PurelyTranscendental.of_algebraicIndependent`.

`PurelyTranscendental.exists_algEquiv_mvRatFunc` identifies such a `K` with the rational function field `MvRatFunc s k` by extending evaluation on the generators to fractions and identifying the generated field with `K`. Conversely, the variables of `MvRatFunc σ k` are algebraically independent, because those of `MvPolynomial σ k` are and the polynomial ring embeds in its fraction field, and they generate the field because every fraction is a quotient of polynomials in the variables. This gives the instance `PurelyTranscendental.mvRatFunc`. The lemma `AlgEquiv.purelyTranscendental` transports the property along a `k`-algebra isomorphism by taking the image of the generating set.

The indexing sets need not be finite.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [030E](https://stacks.math.columbia.edu/tag/030E) | `PurelyTranscendental` | 3 |
| [030E](https://stacks.math.columbia.edu/tag/030E) | `exists_algEquiv_mvRatFunc` | 3, a part of the correctness |
| [030E](https://stacks.math.columbia.edu/tag/030E) | `mvRatFunc` | 3, a part of the correctness |
| [030E](https://stacks.math.columbia.edu/tag/030E) | `AlgEquiv.purelyTranscendental` | 3, a part of the correctness |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/FieldTheory/PurelyTranscendental.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 8 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgEquiv.purelyTranscendental'`, `AlgebraicIndepOn.purelyTranscendental_adjoin`, `AlgebraicIndependent.purelyTranscendental_adjoin_range`, `PurelyTranscendental.ratFunc`, `Transcendental.purelyTranscendental_adjoin`, `exists_intermediateField_purelyTranscendental_and_algebraic`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
