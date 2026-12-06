# The cohomological degree bound for projective twists

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.Vanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`twistOverPullbackIso` identifies the pullback of 𝒪(d) along the morphism induced by any base change with the twist of the same degree on the new projective space. Both twists are defined from the integral model, and their pullback maps to that model compose. Every twist is also quasi-coherent since it is invertible (`isQuasicoherent_twistOver`), and `isPullback_structureMorphism_projectiveSpaceOver` exhibits the structure morphism of ℙⁿ_S as the base change of that of projective n-space over the integers.

For projective n-space over an arbitrary scheme, `isZero_rightDerivedPlus_pushforward_twistOver` gives vanishing of the q-th derived direct image of every twist for q<0 or q>n. The negative part is a general property of right derived functors, and the upper bound uses the cohomological bound for projective space over an affine base and its transfer to base changes of the integral model, applied to that cartesian square.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 III 2.2.2 | `isZero_rightDerivedPlus_pushforward_twistOver` | special case |
| SGA | 7 XI 1.1 | `isZero_rightDerivedPlus_pushforward_twistOver` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceHigherDirectImage/Vanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
