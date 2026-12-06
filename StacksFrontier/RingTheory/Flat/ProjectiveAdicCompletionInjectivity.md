# Universal injectivity of the adic completion map

Module `StacksFrontier.RingTheory.Flat.ProjectiveAdicCompletionInjectivity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R → S` be a ring map with `S` Noetherian, `I` an ideal of `R` and `N` a finite `S`-module with compatible `R`-action. `AdicCompletion.universallyInjective_of_associatedPrimes` proves that the map `N → N̂` into the `I`-adic completion is universally injective over `R`, provided `IS + q` is a proper ideal for every finite `R`-module `Q` (in the universe of `N`) and every associated prime `q` of `N ⊗[R] Q`. The proof reduces to finite test modules `Q`, compares `N̂ ⊗ Q` with the completion of `N ⊗ Q`, and shows injectivity of `N′ → N̂′` for the finite `S`-module `N′ = N ⊗[R] Q` by killing `⋂ₙ IⁿN′` at each associated prime. No Noetherian hypothesis on `R` is needed.

`AdicCompletion.universallyInjective_of_flat_of_fibre_associatedPrimes` assumes `R` and `S` Noetherian and `N` flat over `R`, and asks the condition only for the associated primes `q` of the fibres `N ⊗[R] κ(p)`, where `p` is the contraction of `q` to `R`; the associated primes of every `N ⊗[R] Q` are then among these.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05DL](https://stacks.math.columbia.edu/tag/05DL) | `AdicCompletion.universallyInjective_of_associatedPrimes` | `IS` is `I.map (algebraMap R S)` and `IS + 𝔮` is a supremum of ideals; associatedness is `IsAssociatedPrimeStacks`, the source's definition; the tensor product is written `N ⊗[R] Q`, with `N` on the left, so that it carries its standard `S`-module structure. The source's hypothesis that `R` be Noetherian is dropped: the argument runs entirely over `S`, using Tag 00IQ and Tag 0311 there, so this is strictly more general than the source's statement. |
| [05DM](https://stacks.math.columbia.edu/tag/05DM) | `AdicCompletion.universallyInjective_of_flat_of_fibre_associatedPrimes` | `IS` is `I.map (algebraMap R S)` and `IS + 𝔮` is a supremum of ideals; the contraction `𝔭 = R ∩ 𝔮` is `PrimeSpectrum.comap (algebraMap R S) 𝔮`, and `κ(𝔭)` is its `ResidueField`; the tensor product is written `N ⊗[R] κ(𝔭)`, with `N` on the left, so that it carries its standard `S`-module structure. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/ProjectiveAdicCompletionInjectivity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 11 are kept. The 1 left out are not needed by the results for which the extract is made: `AdicCompletion.comap_comp_algebraMap_residueField`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
