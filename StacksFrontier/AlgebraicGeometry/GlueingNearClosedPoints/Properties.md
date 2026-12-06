# Spreading properness from an open and a local scheme

Module `StacksFrontier.AlgebraicGeometry.GlueingNearClosedPoints.Properties`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let U be a retrocompact open of S, s outside U, and U′ an open containing U and s. For a morphism between two schemes of finite presentation over U′, `exists_open_isProper_baseChange` assumes properness after restriction to U and to `Spec 𝒪_{S, s}`. It gives an intermediate open V containing U and s on which the restricted morphism is proper.

Properness over the local scheme descends to an affine neighbourhood of s, using the presentation as a limit of affine neighbourhoods and descent of properness. Gluing this neighbourhood to U uses Zariski locality of properness on the target. The theorem `exists_open_isProper` applies this to the structure map of a finite-presentation neighbourhood model by viewing it as a morphism to the terminal object of the slice.

These are the properness cases of Tag 0EY3; the hypotheses that U is retrocompact and that s ∉ U are not used by the proof. The results for separatedness, finiteness and étaleness announced in the module docstring are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0EY3](https://stacks.math.columbia.edu/tag/0EY3) | `exists_open_isProper_baseChange` | properties_of_relative_morphism |
| [0EY3](https://stacks.math.columbia.edu/tag/0EY3) | `exists_open_isProper` | properties_of_glued_morphism |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 8.1.2 | `exists_open_isProper_baseChange` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GlueingNearClosedPoints/Properties.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 16 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.GlueingNearPoint.exists_open_etale`, `AlgebraicGeometry.GlueingNearPoint.exists_open_etale_baseChange`, `AlgebraicGeometry.GlueingNearPoint.exists_open_isFinite`, `AlgebraicGeometry.GlueingNearPoint.exists_open_isFinite_baseChange`, `AlgebraicGeometry.GlueingNearPoint.exists_open_isSeparated`, `AlgebraicGeometry.GlueingNearPoint.exists_open_isSeparated_baseChange`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
