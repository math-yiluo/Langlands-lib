# Euler characteristics for a closed immersion

Module `StacksFrontier.AlgebraicGeometry.ClosedImmersionEuler.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let k be a field, f : X → Spec k a morphism and i : Z → X a closed immersion, with Z over k through i ≫ f. `finrank_cohomologyOverField_pushforward_of_isClosedImmersion` gives equality of the dimensions of Hⁿ(Z, G) and Hⁿ(X, i_*G) in each degree n, by the k-linear cohomology comparison. If f is proper, and G and i_*G are coherent, equality of the alternating sums gives `eulerCharacteristic_pushforward_of_isClosedImmersion`: χ(X, i_*G) = χ(Z, G). The coherence witnesses are explicit arguments.

If moreover X is locally Noetherian and G, E, i_*G and i^*E are coherent, `eulerCharacteristic_tensorSheaf_pushforward_of_isClosedImmersion` gives χ(X, i_*G ⊗ E) = χ(Z, G ⊗ i^*E). The projection formula for a closed immersion supplies the sheaf isomorphism before the Euler comparison is applied. Separately, `isFiniteLocallyFreeOfRank_pullback` gives preservation of constant finite locally free rank under pullback along an arbitrary morphism of schemes.

The module docstring also lists χ(X, 𝒪_X ⊗ E) = χ(X, E) and the case G = 𝒪_Z of the tensor identity; neither is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 X 4.4 | `eulerCharacteristic_tensorSheaf_pushforward_of_isClosedImmersion` | (4.4.2), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedImmersionEuler/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.eulerCharacteristic_tensorSheaf_pushforward_unit_of_isClosedImmersion`, `AlgebraicGeometry.eulerCharacteristic_unit_tensorSheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
