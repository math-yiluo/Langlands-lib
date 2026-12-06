# Flatness over the completed ring from the first quotient

Module `StacksFrontier.RingTheory.AdicCompletion.Flat.FlatCompletion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let I be a finitely generated ideal, suppose R/I is Noetherian and M/IM is flat over R/I, and assume Tor₁ᴿ(M,R/I)=0. The theorem `AdicCompletion.isNoetherianRing_and_flat_of_flat_quotient` proves that the I-adic ring completion is Noetherian and M̂ is flat over it.

Noetherianity of the completion is taken from `completion_noetherian`. The Tor and flatness hypotheses give flatness of the higher quotient modules over the corresponding ring quotients. The completion is compared with the inverse limit of these quotients, to which the flat limit criterion applies. The Tor hypothesis is stated for R and M lifted to a common universe. The module docstring also announces flatness of the completion of a flat module over a Noetherian ring and of a completed direct sum of copies of R; neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AGW](https://stacks.math.columbia.edu/tag/0AGW) | `AdicCompletion.isNoetherianRing_and_flat_of_flat_quotient` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 10.2.3 | `AdicCompletion.isNoetherianRing_and_flat_of_flat_quotient` | forward implication |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/AdicCompletion/Flat/FlatCompletion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 15 are kept. The 8 left out are not needed by the results for which the extract is made: `AdicCompletion.flat_directSum`, `adicCompletionCone`, `adicCompletionIsLimit`, `adicCompletion_flat_of_flat`, `adicCompletion_flat_of_flat_general`, `uliftAdicCompletionEquiv`, `uliftQuotientEquiv_mk`, `uliftQuotientEquiv_transition`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
