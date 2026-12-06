# Inverse rotation of the triangle of an admissible sequence

Module `StacksFrontier.Algebra.DifferentialGraded.Module.MappingConeRotation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let K → L → M be an admissible short exact sequence of right DG modules over a DG algebra over a commutative ring. The map `DifferentialGradedModule.desuspendedConnectingHom` is the connecting map shifted back, φ : M[−1] → K; on underlying elements it is x ↦ π(d_L(s(x))) for chosen compatible graded splittings s and π. `resuspensionHom` identifies M with M[−1][1]. The two rotations defined in the file, `rotatedAssociatedTriangle` and `inverseRotatedAssociatedTriangle`, use φ and −φ respectively as first maps.

`inverseRotatedAssociatedTriangle_iso_mappingConeTriangle` identifies the inverse rotation with the cone triangle of −φ. The comparison `comparisonHomNeg` is y ↦ (πy,−gy) from L to C(−φ); `comparisonInvNeg` sends (k,x) ↦ f(k) − s(x). The splitting identities make these inverse DG maps, and the negative cone projection matches g after resuspension. `comparisonHom` and `comparisonInv` are the unsigned maps between L and C(φ). The module docstring also states that `rotatedAssociatedTriangle` is isomorphic to the cone triangle of φ; that isomorphism is not in this file, which proves only the version with −φ.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09KC](https://stacks.math.columbia.edu/tag/09KC) | `inverseRotatedAssociatedTriangle_iso_mappingConeTriangle` | standard cone sign convention |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/MappingConeRotation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 10 are kept. The 2 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.connectingConeTriangle`, `DifferentialGradedModule.rotatedAssociatedTriangle_iso_connectingConeTriangle`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
