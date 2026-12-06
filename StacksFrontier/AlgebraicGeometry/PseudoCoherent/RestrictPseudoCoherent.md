# Restriction preserves pseudo-coherence

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.RestrictPseudoCoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open inclusion in a ringed space, `isPseudoCoherentComplexFrom_restrictComplex` proves that an m-pseudo-coherent complex remains m-pseudo-coherent after degreewise restriction. Around a point of the smaller space, intersect an ambient neighbourhood with the open being restricted to and restrict the strictly perfect approximation there. Exactness preserves the isomorphisms on cohomology above m and the epimorphism at m.

The file constructs the inverse module comparison `CorrespondingOpens.compareInverse` for corresponding ambient and nested opens, proves that it preserves the structure module, direct summands of finite free modules, and strict perfection, and uses it to transport the approximation to the nested open. `isPseudoCoherentFrom_derivedRestrictModules` then gives the analogous result in the derived category, for any chosen derived-category instances on X and on its open subspaces (`HasDerivedCategory`, in independent universes), by taking a complex representative and comparing its restriction with derived restriction.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/RestrictPseudoCoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
