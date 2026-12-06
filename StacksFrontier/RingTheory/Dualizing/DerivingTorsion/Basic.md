# Models and direct systems for local cohomology

Module `StacksFrontier.RingTheory.Dualizing.DerivingTorsion.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Definitions for computing local cohomology with support in an ideal `I` of a commutative ring `R`; the file proves nothing about them beyond their construction.

- `Dualizing.powerTorsionSubmodule`: the elements of `M` killed by some power of `I`; `Dualizing.powerTorsionComplex`: this submodule taken termwise in a complex.
- `Dualizing.kInjectiveRepresentative`: a chosen K-injective complex representing `K ∈ D(R)` (from a functorial K-injective resolution), with `kInjectiveRepresentative_isKInjective` and the isomorphism `Dualizing.kInjectiveRepresentativeIso` to `K`.
- `Dualizing.localCohomology`: the object of `D(R)` given by the power-torsion subcomplex of the chosen K-injective representative of `K`.
- `Dualizing.quotientSingle`: `R/Iⁿ` placed in degree 0; `Dualizing.quotientPowerSucc`: the quotient map `R/Iⁿ⁺¹ → R/Iⁿ`.
- `Dualizing.derivedHomPowers`: for a complex `J`, the sequence `n ↦ Hom^•(R/Iⁿ, J)` in `D(R)`, with transition maps given by precomposition with the quotient maps; `Dualizing.derivedHomPowersOf` takes `J` the chosen representative of `K`.
- `Dualizing.extPowers`: the sequence of `R`-modules `n ↦ Ext^q(R/Iⁿ, K)`, with transition maps given by precomposition with the quotient maps; it takes values in `ModuleCat.{u + 1} R`, where the Ext groups of the standard derived category live.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DerivingTorsion/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 11 are kept. The 1 left out are not needed by the results for which the extract is made: `Dualizing.extPowers_map_succ_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
