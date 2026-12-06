# Affine base change used in the elementary étale setting

Module `StacksFrontier.AlgebraicGeometry.Etale.ElementaryNeighborhood.FlatnessAtPoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a pullback square `hw : IsPullback g' f' f g` of schemes, with f : X ⟶ S affine (`IsAffineHom f`), and a quasi-coherent 𝒪_X-module F, `affineBaseChangeIso` is the isomorphism g^* f_* F ≅ f'_* g'^* F of underived affine base change ([Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)). It is the imported `AlgebraicGeometry.affinePushforwardBaseChangeIso` under another name.

The module docstring's result on flat neighbourhoods after an elementary étale base change (Tag 05KT) is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Etale/ElementaryNeighborhood/FlatnessAtPoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.ElementaryEtaleFlatness.exists_elementaryEtaleNeighborhood_open_flat`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
