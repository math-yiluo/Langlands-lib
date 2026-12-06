# Essentially constant towers satisfy Mittag-Leffler

Module `StacksFrontier.Algebra.Homology.InverseLimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a tower F : ℕᵒᵖ ⥤ Ab, `isMittagLeffler_of_isEssentiallyConstantPro` shows that if F is essentially constant as a pro-object, in this library's sense (`EssentiallyConstantPro.IsEssentiallyConstantPro`: a cone, a left inverse s of its projection at a stage i, and for every j a transition into F(j) that factors through s), then the underlying tower of sets `F ⋙ forget Ab` is Mittag-Leffler.

For a stage j, cofinality gives a stage k with transitions σ : k → i and τ : k → j. An element F(τ)(a) is the projection to j of the cone-point element s(F(σ)(a)), so it is the image of the projection of that element to any stage l mapping to k. Hence the image of F(τ) lies in the image of every transition from a later stage, which is the Mittag-Leffler condition.

The module docstring still describes the cohomology of the limit of a tower of complexes (Tag 070E) and acyclicity of limits over ordinals (Tag 0AAT); neither result is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/InverseLimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 121 declarations of the source file 1 are kept. The 120 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 4 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
