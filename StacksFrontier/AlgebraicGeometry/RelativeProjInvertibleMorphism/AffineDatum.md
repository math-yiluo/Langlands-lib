# Graded section data induced over an open of the base

Module `StacksFrontier.AlgebraicGeometry.RelativeProjInvertibleMorphism.AffineDatum`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For graded power-map data P on `f : T → S`, `valueHom` gives the additive map from sections of `A_n` on `V ⊆ S` to sections of `L^(⊗n)` on `f⁻¹V`. `affineDatum` applies this map to each homogeneous element of the section ring `A(V)` via its corresponding component and regards the values as global sections of powers of `L|_{f⁻¹(V)}` on the open subscheme. Multiplicativity follows from the multiplicativity of ψ across degrees, the homogeneous-component product formula and compatibility of section multiplication with this passage to global sections.

`nonvanishingOpenAt_affineDatum` identifies the nonvanishing open of an induced section with the inverse image of the corresponding open in T. Taking the supremum over positive-degree elements via the component equivalences gives `coveringOpen_affineDatum`, identifying the induced covering open with the inverse image of the covering open computed over V. None of these statements requires V to be affine.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjInvertibleMorphism/AffineDatum.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
