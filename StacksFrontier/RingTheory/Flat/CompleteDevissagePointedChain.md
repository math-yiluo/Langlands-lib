# Pointed chains in complete dévissage

Module `StacksFrontier.RingTheory.Flat.CompleteDevissagePointedChain`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `S` be a finite-type algebra over a commutative ring `R`, `N` a finite `S`-module, and `r`, `q` primes of `R` and `S`. `Module.PointedCompleteDevissage R S N r q` is a complete dévissage over the fixed prime `r` with a pointed datum per stage, such that the first upper prime contracts to `q` and at each transition the next upper prime contracts to the preceding lower prime.

`ofStage` makes a one-stage chain from a pointed stage with surjective stage map, a surjection of finite presentation from `S` onto the upper algebra, an isomorphism of `N` with the stage module, and the contraction of the upper prime to `q`. `cons` prepends a pointed stage to a pointed dévissage, at the head's lower prime and over the same `r`, of a module identified with the head's cokernel; the tail's own contraction condition gives the new link. `toNonemptyCompleteDevissageAt`, given `q ∩ R = r`, substitutes this equation and returns a `Module.NonemptyCompleteDevissageAt R S N q`. The base prime thus stays fixed during the recursion. See [Stacks 05HX](https://stacks.math.columbia.edu/tag/05HX) and [05HZ](https://stacks.math.columbia.edu/tag/05HZ).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/CompleteDevissagePointedChain.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
