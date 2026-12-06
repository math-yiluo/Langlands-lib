# Square-zero quotients in the local lifting criterion

Module `StacksFrontier.RingTheory.FormallySmooth.LocalRings.SquareZeroLifting`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `φ : R →+* S` be a local homomorphism of local rings, and give `R` and `S` their maximal-ideal-adic topologies. The two main theorems are the two directions of the first equivalence of Tag 0DYG, whose statement is in `StacksFrontier.RingTheory.FormallySmooth.LocalRings.LiftingCriterion`.

- `formallySmooth_lifts_local_squareZero`: if `φ` is formally smooth (`IsFormallySmooth`), then for every local ring `A` with nilpotent maximal ideal, every ideal `J` with `J ^ 2 = ⊥` and `A ⧸ J` local, and all local `f : R →+* A`, `gbar : S →+* A ⧸ J` with `gbar ∘ φ = (A → A ⧸ J) ∘ f`, there is a local lift `g : S →+* A` of `gbar` with `g ∘ φ = f`. Bijectivity of the residue map of `gbar`, part of the hypothesis, is not used. Local maps into a ring with nilpotent maximal ideal are continuous for the discrete topology, so formal smoothness applies.
- `lifts_localSquareZero_formallySmooth`: conversely, if such lifts exist whenever the residue map of `gbar` is bijective, `φ` is formally smooth. Given a discrete `A`, a square-zero `J` and continuous `f`, `gbar`, the proof replaces `A ⧸ J` by the image `T` of `gbar` and `A` by the preimage `P` of `T`; `P` is local with nilpotent maximal ideal, and `S → T` is surjective, so its residue map is bijective.

Auxiliary public results: `quotient_maximalIdeal_nilpotent` (a quotient of a local ring with nilpotent maximal ideal has one); `isLocalRing_comap_quotient_squareZero` (the preimage in `A` of a local subring of `A ⧸ J`, `J ^ 2 = ⊥`, is local); `residueField_map_bijective_of_surjective`; `isSemisimpleModule_ideal_of_maximalIdeal_mul_eq_bot` (an ideal killed by the maximal ideal is a semisimple module); and `isSmallExtension_of_surjective_simple_ker` (a surjection of local rings onto an Artinian ring with simple kernel is a small extension).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/FormallySmooth/LocalRings/SquareZeroLifting.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 17 are kept. The 1 left out are not needed by the results for which the extract is made: `isArtinianRing_range_of_continuous_adic`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
