# When the section-ring Proj recovers the scheme

Module `StacksFrontier.AlgebraicGeometry.SectionRingProjMorphism.ToSpecZero`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module L on X, `degZeroRingHom` is a bijective ring homomorphism (`bijective_degZeroRingHom`) identifying the degree-zero piece of the section ring R with `Γ(X, 𝒪_X)`. The lemma `chartRingMap_fromZero` identifies the chart map on this piece with ordinary restriction of functions. For L ample, `projHomOfIsAmple_toSpecZero` deduces that the composite `X → Proj R → Spec R₀` is the canonical affinization map after the degree-zero identification.

For L ample, if `X → Spec Γ(X, 𝒪_X)` is universally closed, `isIso_projHomOfIsAmple` makes `X → Proj R` an isomorphism: separatedness of the structure map of Proj transfers universal closedness to the dense open immersion, and its image is then both closed and dense. The separate lemma `universallyClosed_toSpecΓ` obtains the needed universal closedness from a universally closed map to an affine scheme.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionRingProjMorphism/ToSpecZero.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
