# Chow witnesses and proper direct-image coherence

Module `StacksFrontier.AlgebraicGeometry.ProperCoherenceWitness.ChowStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A dense open of an integral scheme contains the generic point (`genericPoint_mem_of_dense`). Let i : Z → X be a closed immersion with Z integral, π : Y → Z a morphism that is an isomorphism above a dense open, and M an invertible module on Y. By `length_stalk_pushforward_chowTwist`, the stalk of (π ≫ i)_* M at the generic point ξ of the range of i has length one: it is the stalk of M at a point over the generic point of Z, a module of rank one over a local ring isomorphic to the function field of Z. If π_* M is quasi-coherent, `supp_pushforward_chowTwist` shows that the support of (π ≫ i)_* M is exactly the range of i, since it lies in that range, contains ξ and is stable under specialization; `chowTwistGenericStalk_of_isQuasicoherent` packages the two clauses.

`hasGenericCoherentWitness` uses the Chow twist with coherent direct images to construct all the generic witnesses. The closed immersion kills the generic stalk by the maximal ideal and carries its coherent pushforward on Z to a coherent sheaf on X. The support and length calculations supply the other inputs to dévissage.

`higherDirectImageIsCoherent` proves Rⁱf_*F coherent for a proper morphism to a locally Noetherian scheme and a coherent module F, in every natural degree (Tag 02O5). The affine-base assertion and ordinary pushforward case are also stated. Over an affine locally Noetherian base, `moduleFinite_cohomology` proves Hⁱ(X,F) finite over the base ring (Tag 02O6).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02O5](https://stacks.math.columbia.edu/tag/02O5) | `higherDirectImageIsCoherent` |  |
| [02O5](https://stacks.math.columbia.edu/tag/02O5) | `isCoherent_pushforward` |  |
| [02O6](https://stacks.math.columbia.edu/tag/02O6) | `moduleFinite_cohomology` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 7.1.10 | `genericPoint_mem_of_dense` | special case |
| EGA | III 2.2.5 | `isCoherent_pushforward` | partial |
| EGA | III 3.2.3 | `moduleFinite_cohomology` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperCoherenceWitness/ChowStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
