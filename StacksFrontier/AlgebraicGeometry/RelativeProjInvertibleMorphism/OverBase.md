# Compatibility of the relative Proj morphism with the base

Module `StacksFrontier.AlgebraicGeometry.RelativeProjInvertibleMorphism.OverBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a graded sheaf algebra on S. Over an affine open `V ⊆ S`, take graded section data `ψ` in the powers of an invertible module on Y, and a map `F : Y → S` factoring through V. If each scalar in `Γ(V, 𝒪_S)` acts in degree zero by pullback along F times the image of 1, `chartToProj_comp_projInclusionToOpen_ι` says the chart morphism over a positive-degree nonvanishing locus, followed by `Proj A(V) → V ⊆ S`, is F restricted. This follows by evaluating its homogeneous ratio on degree-zero elements. As the charts cover the covering open, the glued morphism satisfies the same identity (`glued_comp_projInclusionToOpen_ι`).

For a `GradedPowerMap`, `affineDatum_toFun_gradeZeroHom` derives the scalar condition by writing a scalar as a multiple of the source algebra's unit and using module-linearity. Preservation of the unit is not assumed. Theorem `globalMorphism_comp_toBase` states `P.globalMorphism rp ≫ rp.toBase = P.toBase`: the global morphism to relative Proj lies over S. It is checked on the inverse images of the affine opens of S.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjInvertibleMorphism/OverBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
