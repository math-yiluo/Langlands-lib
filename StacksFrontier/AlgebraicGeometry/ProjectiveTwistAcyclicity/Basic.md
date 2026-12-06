# Acyclicity of nonnegative twists over an affine base

Module `StacksFrontier.AlgebraicGeometry.ProjectiveTwistAcyclicity.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For projective n-space over an affine scheme W, `isZero_Hgroup_twistOver_of_isAffine` proves vanishing of positive-degree cohomology of 𝒪(d) for every d≥0. Over the spectrum of a ring (`isZero_Hgroup_twistOver_specOf`) this follows from the vanishing on the Proj of the polynomial ring by comparing the two twists. An affine W is isomorphic to its global-section spectrum, and the induced morphism of projective spaces is an isomorphism, being a base change of one (the instance `isIso_projectiveSpaceOverMap`), so the vanishing transports to W.

`isZero_Hgroup_tensorPowModule` expresses the result for nonnegative tensor powers of the hyperplane sheaf. Thus `twistAcyclicity_projectiveSpace` provides the eventual-acyclicity condition with bound zero.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 III 2.2.2 | `isZero_Hgroup_twistOver_specOf` | special case |
| SGA | 6 III 2.2.2 | `twistAcyclicity_projectiveSpace` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveTwistAcyclicity/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
