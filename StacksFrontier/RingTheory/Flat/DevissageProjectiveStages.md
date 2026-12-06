# Propagation of flatness through the stages of dévissage

Module `StacksFrontier.RingTheory.Flat.DevissageProjectiveStages`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a tower of commutative algebras `R → A → B` with going up for `A → B`, `Module.flat_localizedModule_atPrime_under_iff_of_unique_prime_over` (Tag 00EA for modules) identifies `R`-flatness of a `B`-module localized at a prime `p` of `A` with its `R`-flatness after localization at a prime `q` of `B` that is the only prime above `p`. The proof shows that the two localizations of the ring agree and compares the induced localized modules. `Module.flat_localizedModule_congr` transfers such flatness along a linear isomorphism, and `Module.flat_localizedModule_coker_of_flat_localizedModule_of_projective_finsupp` is the flatness half of Tag 05I3 (1) ⟹ (3): flatness of `N_q` gives flatness of the localized cokernel of `α`.

For a complete dévissage over the maximal ideal of a local ring `R`, `Module.CompleteDevissage.flat_localizedModule_stage` assumes `R`-projective lower algebras and `R`-flatness of `N_q`, and propagates flatness to `(Mᵢ)` localized at a chosen prime `pᵢ` of each `Bᵢ`, given primes of the `Aᵢ` that are the unique ones above the `pᵢ` and contract as prescribed along `S → A₀` and the transitions. The induction on the stage index identifies the first localization with `N_q`, gets flatness of the localized cokernel of the current stage map, and moves it to the next stage through the cokernel isomorphism and Tag 00EA. `Module.NonemptyCompleteDevissageAt.flat_localizedModule_stage` takes the primes from the pointed data, and `Module.NonemptyCompleteDevissageAt.injective_alpha_of_flat` deduces injectivity of every stage map.

`Module.CompleteDevissageAt.projective_lowerAlgebra` supplies projectivity. Therefore, when `q` contracts to the maximal ideal and `N_q` is `R`-flat, `Module.CompleteDevissageAt.finitePresentation_of_flat` gives finite presentation of `N` over `S` (assuming `S` finitely presented over `R`) and `Module.CompleteDevissageAt.free_of_flat` gives freeness of `N` over `R`. See [Stacks 05I4](https://stacks.math.columbia.edu/tag/05I4), [05I3](https://stacks.math.columbia.edu/tag/05I3) and [00EA](https://stacks.math.columbia.edu/tag/00EA).

The module docstring also announces the decomposition `Module.CompleteDevissageAt.nonempty_linearEquiv_directSum_of_flat` and the combined statement `Module.CompleteDevissageAt.finitePresentation_free_linearEquiv_directSum_of_flat`, which are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/DevissageProjectiveStages.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 10 are kept. The 4 left out are not needed by the results for which the extract is made: `Module.CompleteDevissageAt.finitePresentation_free_linearEquiv_directSum_of_flat`, `Module.CompleteDevissageAt.geometricallyIrreducible_lowerAlgebra`, `Module.CompleteDevissageAt.nonempty_linearEquiv_directSum_of_flat`, `Module.CompleteDevissageAt.smooth_lowerAlgebra`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
