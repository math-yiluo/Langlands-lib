# Module decompositions from complete dévissage at a prime

Module `StacksFrontier.RingTheory.Flat.DevissageDecomposition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a complete dévissage at a prime of `S`, `Module.CompleteDevissageAt.nonempty_linearEquiv_directSum` gives an `R`-linear isomorphism `N ≃ ⨁ᵢ (Fin rᵢ →₀ Bᵢ)`, if the stage maps `αᵢ : Bᵢ^⊕rᵢ → Mᵢ` are injective and the lower algebras `Bᵢ` are `R`-projective. `Module.CompleteDevissageAt.free` then gives `R`-freeness of `N` when `R` is local. `Module.CompleteDevissageAt.finitePresentation` gives finite presentation of `N` over `S` from injectivity of the stage maps and finite presentation of `S` over `R`, without projectivity of the lower algebras. The nonempty case applies the results of `DevissageTail`; in the empty case `N = 0`.

`Module.CompleteDevissage.projective_lowerAlgebra` proves that every lower algebra is projective over `R`: smoothness gives geometrically reduced fibres (Tag 056T), hence geometrically integral ones, and the projectivity theorem for flat algebras with geometrically integral fibres (Tag 05FT) applies. `Module.CompleteDevissage.injective_alpha` and the pointed version `Module.NonemptyCompleteDevissageAt.injective_alpha` prove injectivity of every `αᵢ` by Tag 05I3, (1) ⟹ (3), when `R` is local, the base prime is maximal, each `Bᵢ` is projective, and every stage module localized at its stage prime is `R`-flat. This last hypothesis concerns all stages individually; the downward recursion of Tag 05I4 that would derive it from flatness of `N_q` is not in the file. See [Stacks 05I4](https://stacks.math.columbia.edu/tag/05I4) and [05I3](https://stacks.math.columbia.edu/tag/05I3).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/DevissageDecomposition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
