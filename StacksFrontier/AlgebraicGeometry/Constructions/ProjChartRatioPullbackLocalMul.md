# Pullback of local products of tensor-power sections

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjChartRatioPullbackLocalMul`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of ringed spaces and an invertible module L, `pullbackIntPowIso_pullbackUnit_mulBilinear` shows that the pullback of a local product in integer tensor powers agrees with the product of the pulled-back sections. The proof applies the tensor comparison to the unit images of the two sections, then uses compatibility of the power isomorphisms with coherent multiplication.

For a morphism of schemes k and an invertible module M, `pullPowSection` sends a section of the n-th natural tensor power on W to a section of the corresponding power of k^*M on k⁻¹W by transport through integer tensor powers, and `pullPowSection_localMulSections` proves the corresponding multiplicativity. Applying it to an open inclusion and taking sections on the whole open subscheme gives `restrictPowSection_localMulSections`. These are section identities over the inverse image of the original open; no affineness or flatness of the morphism is required.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjChartRatioPullbackLocalMul.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjChartRatioPullbackLocalMul.invZ`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
