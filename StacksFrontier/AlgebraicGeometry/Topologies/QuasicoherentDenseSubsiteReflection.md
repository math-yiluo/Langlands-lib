# Detecting quasi-coherence on a dense subsite

Module `StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentDenseSubsiteReflection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a fully faithful functor `i : C ⥤ D` making `(C, J)` a dense subsite of `(D, K)`, with the same object and morphism universes, restriction `moduleRestrictionOfUniv` of modules over a ring sheaf `R` to modules over the restricted ring is an equivalence at module universes of the form `max u v w` (`moduleRestrictionEquivalenceOfUniv`). Essential surjectivity (`essSurj_moduleRestrictionOfUniv`) holds because the direct image along `i` is fully faithful, so the counit of its adjunction with restriction is an isomorphism. `subsiteRestrictionUnitIso` matches the unit sheaves. `hasGlobalPresentation_of_subsiteRestriction` transports the free coproducts and cokernel of a restricted presentation along the inverse equivalence, using its compatibility with lifting section universes.

`coversTop_obj_of_coversTop` sends a covering family of the subsite to one of the ambient site by cover density and transitivity of covering sieves. `isQuasicoherentOnSite_of_subsiteRestriction` then reflects quasi-coherence: use a covering family with global presentations on the subsite, and transfer each presentation on the corresponding dense slice. `isQuasicoherentOnSite_subsiteRestriction_iff` combines this with preservation under restriction. The ring on the smaller site is the restricted ring, not an arbitrary other coefficient sheaf.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Topologies/QuasicoherentDenseSubsiteReflection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
