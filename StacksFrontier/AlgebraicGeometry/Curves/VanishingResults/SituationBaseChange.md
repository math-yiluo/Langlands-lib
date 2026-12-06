# Field extension of the standing curve situation

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.SituationBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `CohenMacaulayCurveSituation` over k and a field K in the same universe with an `Algebra k K` instance, `baseChange` constructs the chosen pullback X_K = X ×_{Spec k} Spec K with its second projection to Spec K; `baseChange_k`, `baseChange_X` and `baseChange_f` record these components by `rfl`. Properness survives base change, dimension is preserved by extension of fields, and the global sections comparison identifies K with Γ(X_K,𝒪). The data therefore satisfy the same standing hypotheses. `algebraicClosure` takes K to be the algebraic closure of k, whose field is algebraically closed by the instance `isAlgClosed_algebraicClosure_k`, with `algebraicClosureProj` the first projection to X.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01W4](https://stacks.math.columbia.edu/tag/01W4) | `AlgebraicGeometry.IsProper.isStableUnderBaseChange` | the proper case |
| [01W4](https://stacks.math.columbia.edu/tag/01W4) | `AlgebraicGeometry.universallyClosed_isStableUnderBaseChange` | the universally closed case |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 IX 2.4 | `AlgebraicGeometry.universallyClosed_isStableUnderBaseChange` | partial |
| SGA | 1 VIII 4.7 | `AlgebraicGeometry.universallyClosed_isStableUnderBaseChange` | necessity |
| SGA | 3 V 6.1 | `AlgebraicGeometry.universallyClosed_isStableUnderBaseChange` | partial |
| EGA | II 5.4.9 | `AlgebraicGeometry.universallyClosed_isStableUnderBaseChange` | 5.4.2(iii) |
| EGA | IV 2.4.3 | `AlgebraicGeometry.universallyClosed_isStableUnderBaseChange` | (iii) |
| EGA | IV 2.6.4 | `AlgebraicGeometry.universallyClosed_isStableUnderBaseChange` | (ii) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/SituationBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
