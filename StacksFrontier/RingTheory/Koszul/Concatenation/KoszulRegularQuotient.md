# Koszul regularity of the tail in the quotient

Module `StacksFrontier.RingTheory.Koszul.Concatenation.KoszulRegularQuotient`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If a sequence and its concatenation with a second sequence are both Koszul-regular, the image of the second sequence modulo the first is Koszul-regular. `Koszul.koszulRegular_quotient_of_koszulRegular_append` uses the first Koszul augmentation, which is a quasi-isomorphism, and tensors it with the free terms of the second Koszul complex. This identifies the relevant total homology with that of the second sequence over the quotient.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [068M](https://stacks.math.columbia.edu/tag/068M) | `koszulRegular_quotient_of_koszulRegular_append` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Koszul/Concatenation/KoszulRegularQuotient.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
