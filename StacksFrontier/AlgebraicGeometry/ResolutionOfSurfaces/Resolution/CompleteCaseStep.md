# The completed-stalk finite-algebra bound in the complete surface case

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.CompleteCaseStep`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let B → A be an injective finite map of complete Noetherian local normal domains with A two-dimensional, and suppose Spec B has a resolution Y. The normalization of the fibre product in the function field of A gives a normal modification X over Spec A and a finite morphism to Y. The singular locus of X is finite.

At every singular point of X the completed stalk is a two-dimensional normal domain, finite and faithful over some complete regular local ring R of dimension two, of module rank at most the rank of A over B. The statement only asserts that R exists; in the proof it is the completion of the stalk of Y at the image of the point (`CompleteCaseStep.exists_finite_adicCompletion_stalk`). To obtain the bound, choose an affine open in Y, compute the section-ring rank from the degree of the function field extension, and use the factor for the selected prime in the finite algebra after completion (`CompleteCaseStep.exists_algebra_adicCompletion_stalk_of_isFinite`, for any finite morphism). Excellence preserves normality when completing the stalk of X.

`exists_normal_modification_completedStalk_finite_of_isResolution` packages this reduction step for Tag 0BGN. It assumes the resolution over B and does not assert that the newly constructed modification X is regular.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/CompleteCaseStep.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
