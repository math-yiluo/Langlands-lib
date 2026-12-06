# Evaluating local sections of the internal Hom complex

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.EvaluatingSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A degree-n section of the internal Hom over U is read as a degree-n cochain on the slice over U. The operation `applyHomSectionOver` evaluates its p-to-q component, with q=p+n, on a degree-p section over a map V → U. It respects further restriction and is additive and linear in each section. The Leibniz rule `applyHomSectionOver_differential` evaluates the differential of a Hom section as d(f(x)) + (−1)ⁿ⁺¹ f(dx); `applyHomSectionOver_homMap` says that `homMap g f` acts by precomposition with g and postcomposition with f; and `homSection_ext` says that a section of the internal Hom complex is determined by the values of all such evaluations.

Fixing the input section k over U gives the morphisms `evaluateHomSectionPresheafMap` and `evaluateHomSectionMap` on the slice over U, which over W → U evaluate a Hom section on the restriction of k (`evaluateHomSectionMap_app'`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EvaluatingSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 24 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.evaluateHomSectionMap_app`, `AlgebraicGeometry.RingedSite.evaluateHomSectionMap_app_id`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
