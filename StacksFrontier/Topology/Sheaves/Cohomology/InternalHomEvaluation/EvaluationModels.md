# Derived internal Hom maps induced by isomorphisms

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHomEvaluation.EvaluationModels`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed site, with one universe u for the site, its rings and the sections of modules, admitting sheafification of abelian sheaves with `WEqualsLocallyBijective`, and with a derived category D(𝒪) of 𝒪-modules whose morphisms lie in a universe d. Let `Hd` be a derived internal Hom datum (`DerivedInternalHom`): a bifunctor RHom on D(𝒪), contravariant in its first variable, with its comparison to internal Hom complexes on K-injective targets.

`AlgebraicGeometry.RingedSite.isIso_derivedSheafHomMap_of_isIso` proves that for isomorphisms a : A' → A and b : B → B' in D(𝒪) the induced morphism `derivedSheafHomMap` from RHom(A, B) to RHom(A', B') is an isomorphism. Its inverse is the morphism induced by a⁻¹ and b⁻¹; the proof uses the identity and composition laws of `derivedSheafHomMap`.

The module docstring describes the derived evaluation morphism RHom(L, M) ⊗^L K → RHom(RHom(K, L), M) of Tag 0A97 and criteria for its invertibility; the file holds none of them, only the lemma above.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHomEvaluation/EvaluationModels.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.derivedSheafHomEvaluation_eq_conjugate`, `AlgebraicGeometry.RingedSite.isIso_derivedSheafHomEvaluation_iff_isIso_Q_map`, `AlgebraicGeometry.RingedSite.isIso_derivedSheafHomEvaluation_iff_quasiIso`, `AlgebraicGeometry.RingedSite.isIso_derivedSheafHomEvaluation_of_iso`, `AlgebraicGeometry.RingedSite.isIso_derivedSheafHomEvaluation_of_quasiIso`, `Stacks.SheafOfModules.isIso_conjugate_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
