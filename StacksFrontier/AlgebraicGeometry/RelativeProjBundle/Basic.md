# The projective bundle of a quasi-coherent module

Module `StacksFrontier.AlgebraicGeometry.RelativeProjBundle.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent `𝒪_X`-module F on a scheme X, `Stacks.RelativeProj.projectiveBundle` is `P(F) = Proj_X(Sym (F))`, and `projectiveBundleToBase` is its structure morphism to X. These abbreviations apply the relative Proj and projection constructions to the relative Proj situation `symmetricSituationOfQuasicoherent` for the symmetric algebra of F. Neither finite rank nor local freeness is assumed; these declarations specify the bundle and projection, not its twists.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01OB](https://stacks.math.columbia.edu/tag/01OB) | `projectiveBundle` | the projective bundle and its projection |
| [01OB](https://stacks.math.columbia.edu/tag/01OB) | `projectiveBundleToBase` | the projective bundle and its projection |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.1.1 | `projectiveBundle` | P(E) itself |
| EGA | II 4.1.1 | `projectiveBundleToBase` | projection to Y |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjBundle/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
