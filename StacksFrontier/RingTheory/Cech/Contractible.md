# Contracting the extended Čech complex when a generator is a unit

Module `StacksFrontier.RingTheory.Cech.Contractible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a commutative ring, f : Fin r → R and M an R-module, and suppose f i is a unit. Then the localization map M_{f|S∖{i}} → M_{f|S} is bijective (`Stacks.CechContractible.cechι_bijective_of_isUnit`), and for i ∈ S `cechιInvEquivOfIsUnit` is its inverse. The contracting homotopy `cechHomotopyHom` sends the summand of a subset S containing i to the summand of S∖{i} by this inverse multiplied by the Čech sign of i in S, and is zero on the other summands. The sign relations cancel the contributions of the other indices, so dh + hd is the identity in each degree (`cechHomotopyHom_comm`); `contractingHomotopy` packages this as a homotopy from the identity of `Cech.cechComplex f M` to zero.

`cechComplex_nullHomotopic` (Tag 0G6J): if some f i is a unit, the identity chain map of the extended alternating Čech complex of M is homotopic to zero.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0G6J](https://stacks.math.columbia.edu/tag/0G6J) | `cechComplex_nullHomotopic` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Cech/Contractible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
