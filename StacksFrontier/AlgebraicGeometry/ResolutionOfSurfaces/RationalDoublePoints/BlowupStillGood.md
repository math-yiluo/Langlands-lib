# Completion and normality after blowing up a rational surface singularity

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.BlowupStillGood`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a two-dimensional Nagata local normal domain defining a rational singularity, and assume that its completion `A^` at the maximal ideal is a normal domain. `definesRationalSingularity_adicCompletion_and_isNormalDomain_stalk_blowUp` proves that `A^` defines a rational singularity and that, for every closed point `x` of the blowup of `Spec(A)` in its maximal ideal, the completion of the stalk `𝒪_{X,x}` is a normal domain. The proof applies `definesRationalSingularity_and_isNormalDomain_stalk_blowUp_maximalIdeal`, supplying that `A^` has dimension two, the strict-transform comparison, descent of the relevant cohomology vanishing under completion, and normality of the maximal-ideal blowup. Normality of `A^` is a hypothesis.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BG7](https://stacks.math.columbia.edu/tag/0BG7) | `definesRationalSingularity_adicCompletion_and_isNormalDomain_stalk_blowUp` | both clauses: the completion A^ defines a rational singularity, and at every closed point of the blowup of Spec(A) in the maximal ideal the completed local ring is a normal domain |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/BlowupStillGood.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
