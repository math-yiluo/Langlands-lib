# Projective immersions from eventual stalk generation

Module `StacksFrontier.AlgebraicGeometry.ProductFamilyRatio.Consequences`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let L be ample and invertible on X, with f : X → S locally of finite type. If sufficiently high powers of L have finite global families generating every stalk, `exists_immersion_projectiveSpaceOver_of_isAmple` gives a positive threshold such that for each natural degree d at least that threshold there is an immersion over S into a finite-dimensional projective space, pulling its twisting sheaf back to Lᵈ.

The proof supplies the initial chart immersion, the identification of the twist pullback, and preservation of immersion under products of generating families. It still takes eventual stalk generation as the explicit input `hgen`, so the statement has that additional premise compared with Tag 01VS. The module docstring also announces immersions in every degree `N + d k` of an arithmetic progression, without that premise, and the gap condition derived from it, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProductFamilyRatio/Consequences.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.ProductFamilyRatio.hasImmersionTwistOver_multiples_of_isAmple`, `Stacks.ProductFamilyRatio.immersionTwistGap_of_eventuallyGeneratesStalksPowers`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
