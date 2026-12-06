# Fibre regularity under open immersion

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.FiberSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A ring isomorphism carries a regular sequence to a regular sequence (`RingEquiv.isRegular_map`). For a global section, its germ after restriction to a fibre is the image of its germ on the source (`germ_fiberι_appTop_apply`). `isRegular_fiber_comp_of_isOpenImmersion`: for an open immersion `i : Y ⟶ X` and `f : X ⟶ S`, a family in `𝒪_{X, i y}` that is regular in the local ring of the fibre of `f` maps to a family in `𝒪_{Y, y}` that is regular in the local ring of the fibre of `i ≫ f`, since both fibre stalks identify with the same quotient. The file also shows that fibres of a morphism locally of finite type are locally Noetherian (`isLocallyNoetherian_fiber`), by passing to a residue-field base change.

Stacks Project, Lemma 37.24.1 (Tag 06LI).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/CohenMacaulaySlice/FiberSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
