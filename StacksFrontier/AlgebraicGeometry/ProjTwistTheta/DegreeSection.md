# Compatibility of Proj twist maps with homogeneous sections

Module `StacksFrontier.AlgebraicGeometry.ProjTwistTheta.DegreeSection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a graded ring homomorphism ψ from A to B and a homogeneous element a of degree n in A, `twistMap_degreeSection` identifies the image of the associated global section of 𝒪(n) under the canonical twist comparison. After restricting to the domain of the induced Proj morphism, it is the section associated to ψ(a), with both sections transported by the units of pullback–pushforward adjunctions.

In the adjoint form of the comparison, the formula is pointwise: the homogeneous fraction a/1 becomes ψ(a)/1. Compatibility of the adjunction units with the identification of restriction and pullback translates this into the assertion about pullbacks.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01MY](https://stacks.math.columbia.edu/tag/01MY) | `twistMap_degreeSection` | part (1), homogeneous global sections |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTwistTheta/DegreeSection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
