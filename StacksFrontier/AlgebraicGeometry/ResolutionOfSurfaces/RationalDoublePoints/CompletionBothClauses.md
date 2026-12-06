# Conditional rationality and normality statements after completion

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.CompletionBothClauses`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a two-dimensional normal Nagata local domain defining a rational singularity and having normal domain completion. `isNormalDomain_adicCompletion_stalk_blowUp_maximalIdeal_of_definesRationalSingularity` shows that the completed stalk at each closed point of the maximal-ideal blowup is a normal domain. `definesRationalSingularity_and_isNormalDomain_stalk_blowUp_maximalIdeal` pairs that conclusion with rationality of the completed base ring.

Both statements carry three additional inputs: strict-transform open immersion over the punctured spectrum for modifications of the completion, descent of cohomology vanishing from completion, and normality of the maximal-ideal blowup in the rational setting. They are hypotheses of both theorems and are not proved in the file; the proofs combine them with results of other files.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/CompletionBothClauses.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
