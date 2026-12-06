# Comparing projective spaces over isomorphic bases

Module `StacksFrontier.AlgebraicGeometry.FiniteMorphismProjective.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Projective space `projectiveSpaceOver n S`, written ℙⁿ_S, is the fibre product of S and the integral model of projective n-space over the terminal scheme. For an isomorphism `e : S ≅ T`, `baseTransport n e : ℙⁿ_S ⟶ ℙⁿ_T` is the morphism given by the universal property of the pullback, from the first projection followed by e and the second projection. The simp lemmas `baseTransport_fst` and `baseTransport_snd` (with their `_assoc` forms) say that it induces e on the projection to the base and leaves the projection to the integral model unchanged. With them, the instance `isIso_baseTransport` shows that `baseTransport n e.symm` is an inverse, checked on both projections.

The H-projectivity of a finite morphism over an affine base, the chart immersion into projective space and its properties, and the local statements over an arbitrary base, all announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteMorphismProjective/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 6 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.FiniteMorphismProjective.chartImmersion`, `Stacks.FiniteMorphismProjective.chartImmersion_projToSpecCoeff`, `Stacks.FiniteMorphismProjective.chartImmersion_projToSpecCoeff_assoc`, `Stacks.FiniteMorphismProjective.exists_openCover_isHProjective`, `Stacks.FiniteMorphismProjective.isClosedImmersion_specMap_awayEval`, `Stacks.FiniteMorphismProjective.isHProjective_morphismRestrict`, `Stacks.FiniteMorphismProjective.isHProjective_of_isFinite_of_isAffine`, `Stacks.FiniteMorphismProjective.isImmersion_chartImmersion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
