# Derived pullback along an isomorphism of ringed spaces

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.ExactAlongAnIsomorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X and Y be ringed spaces (`RingedSpace.{u, u}`). The file proves that along an isomorphism the derived pullback is the functor that degreewise pullback induces on derived categories.

Two instances on the pullback f^* of sheaves of modules: for every morphism f it preserves finite colimits, and `preservesFiniteLimits_modulePullback_of_isIso` shows that it preserves finite limits when f is an isomorphism, since f^* is then an equivalence. For an isomorphism e : X ≅ Y, `derivedPullbackIsoMapDerivedCategory` is a natural isomorphism Le.hom^* ≅ D(e.hom^*) between the derived pullback `derivedPullback` and `mapDerivedCategory` of degreewise pullback; `derivedPullbackIsoMapDerivedCategoryOfIsIso` is the same for a morphism f with `[IsIso f]`. The induced functor exists because e.hom^* is exact; it is a left derived functor of degreewise pullback since degreewise pullback followed by localization already inverts the quasi-isomorphisms (`Functor.isLeftDerivedFunctor_of_inverts`), and the isomorphism comes from the uniqueness of left derived functors.

The derived categories are the standard models (`HasDerivedCategory.standard` is a local instance).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/ExactAlongAnIsomorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
