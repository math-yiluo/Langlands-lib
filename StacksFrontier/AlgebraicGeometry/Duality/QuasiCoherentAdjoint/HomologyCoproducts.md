# Homology of coproducts in derived categories

Module `StacksFrontier.AlgebraicGeometry.Duality.QuasiCoherentAdjoint.HomologyCoproducts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an abelian category with the relevant coproducts, the coproduct of a family of short complexes is formed componentwise. If the coproduct functor preserves homology, `homologyCoprodShortComplexIso` gives the resulting homology comparison. The functor taking a cochain complex to its three terms around degree n preserves these coproducts, yielding `isoCoproductHomologyCochainComplex`.

In a Grothendieck abelian category whose universe parameter is that of the index type, localization at the quasi-isomorphisms preserves coproducts, and `isoCoproductHomologyDerived` identifies the degree-n homology of a derived coproduct with the coproduct of the degree-n homologies; it is an isomorphism of objects, with no statement about the coproduct injections. Thus if a weak Serre property B is closed under such sums in the abelian category, the full subcategory of the derived category defined by imposing B on all homology objects is closed under the same sums (`derivedCategoryB_isClosedUnderCoproducts`). This is the abstract direct-sum step of Tag 08DT.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/QuasiCoherentAdjoint/HomologyCoproducts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
