# The Cohen–Macaulay sheaf in a concentrated dualizing complex

Module `StacksFrontier.AlgebraicGeometry.Duality.CohenMacaulayDualizingModule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let K be a dualizing complex on a locally Noetherian scheme X, in any model of D(𝒪_X), whose cohomology vanishes outside a single degree n. Then `sheafIsCohenMacaulay_homology_of_concentrated` shows that Hⁿ(K) is a Cohen–Macaulay 𝒪_X-module, whatever n is. On an affine open use the ring-level dualizing model. Localizing at the prime of a point preserves the model and its concentration; the surviving module is maximal Cohen–Macaulay over that local ring. The identification with the sheaf stalk gives the pointwise depth inequalities.

If X is moreover connected and Cohen–Macaulay, `exists_coherent_cohenMacaulay_iso_single_of_connected` gives an n with Hⁿ(K) coherent and Cohen–Macaulay and K ≅ Hⁿ(K)[−n]. It combines `exists_coherent_iso_single_of_connected`, which gives the concentration and coherence, with the theorem above.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AWT](https://stacks.math.columbia.edu/tag/0AWT) | `sheafIsCohenMacaulay_homology_of_concentrated` | the dualizing module is Cohen--Macaulay, at an arbitrary degree of concentration |
| [0AWT](https://stacks.math.columbia.edu/tag/0AWT) | `exists_coherent_cohenMacaulay_iso_single_of_connected` | the final assertion, in full |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/CohenMacaulayDualizingModule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
