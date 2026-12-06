# Sections of a strict transform on an affine chart

Module `StacksFrontier.AlgebraicGeometry.Blowup.StrictTransformChartRing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X → S and S′ → S be scheme morphisms, E an ideal on S′, and F a quasi-coherent module on X. Suppose the exceptional-complement inclusion in X×ₛS′ is quasi-compact. Let V be an affine open of X×ₛS′ contained in the inverse image of an affine open U of X, with inverse-image ideal of E generated on V by a. Then `sectionsSheafEquivQuotientTorsionBaseChange` identifies the strict-transform sections over V with extension of scalars of Γ(U,F) to Γ(V,𝒪), modulo elements killed by some power of a. The base-change identification of affine pullback sections is linear over Γ(V,𝒪), so it carries the a-power torsion submodule to the corresponding torsion submodule.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformChartRing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
