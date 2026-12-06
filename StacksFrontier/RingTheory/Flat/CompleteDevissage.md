# Data of a complete dévissage

Module `StacksFrontier.RingTheory.Flat.CompleteDevissage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R → S` be a ring map of finite type and `N` a finite `S`-module. The file holds three definitions and their instances.

- `Module.CompleteDevissage R S N r`, for a prime `r` of `R` (Tag 05HX): stages `i = 0, …, stepCount` with `R`-algebras `A i` and `B i` (in the universe of `R`), finite `A i`-modules `M i`, a finite surjection of finite presentation `toA₀ : S → A 0` with `N ≅ M 0`, finite maps `toLeft i : B i → A i`, surjections of finite presentation `toRight i : B i → A (i+1)`, and `B i`-linear maps `alpha i : (Fin (multiplicity i) →₀ B i) → M i`. Each `B i` is smooth over `R` with geometrically irreducible fibres, `rB i` is prime and `alpha i` becomes bijective over its residue field, the cokernel of `alpha i` is `M (i+1)`, and the last `alpha` is surjective.
- `Module.NonemptyCompleteDevissageAt R S N q`, for a prime `q` of `S`: a complete dévissage over `q ∩ R` with primes `lowerPrime i` of `B i` over `q ∩ R` and `upperPrime i` of `A i`, the unique prime over `lowerPrime i`, compatible with `toA₀` (contracting to `q`) and with the transition maps; each residue field extension at `lowerPrime i` is purely transcendental, the corresponding point of the fibre lies in the support of the fibre module, and `Algebra.relativeDimension R (B i)` equals the local dimension of that support there.
- `Module.CompleteDevissageAt R S N q` (Tag 05HZ): either `empty`, for `N` zero, or `nonempty` with the data above; `length`, `lowerAlgebra` and `multiplicity` read off the stages.

## Watch for

Tag 05HZ as printed has no empty case; the constructor `empty`, which requires `N` to be zero, is this library's convention. A nonempty dévissage at `q` puts `q` in the support of `N`. Stages are indexed from `0`, and the finite free module `B i^⊕r` is `Fin r →₀ B i`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05HX](https://stacks.math.columbia.edu/tag/05HX) | `CompleteDevissage` |  |
| [05HZ](https://stacks.math.columbia.edu/tag/05HZ) | `CompleteDevissageAt` | the empty dévissage of N = 0 is added as the repository's convention; the nonempty case is the printed definition |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/CompleteDevissage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 75 declarations of the source file 71 are kept. The 4 left out are not needed by the results for which the extract is made: `Module.CompleteDevissage.instIsPrimeBMapRingHomAlgebraMap`, `Module.NonemptyCompleteDevissageAt.instIsPrimeAToCompleteDevissageUpperPrime`, `Module.NonemptyCompleteDevissageAt.instLiesOverBToCompleteDevissageLowerPrimeUnder`, `Module.NonemptyCompleteDevissageAt.instPurelyTranscendentalResidueFieldUnderBToCompleteDevissageLowerPrime`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
