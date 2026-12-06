# Pseudo-coherence of a derived object concentrated in one degree

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.BoundedAboveCohomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space and let E in D(𝒪_X) lie in both truncation bounds ≥a and ≤a. If its degree-a cohomology, placed in degree zero, is (m−a)-pseudo-coherent, `isPseudoCoherentFrom_of_isGE_of_isLE` proves that E is m-pseudo-coherent. Such an E is isomorphic to that cohomology sheaf placed in degree a. The shift lemma supplies the degree adjustment and the isomorphism transports the property. The result requires concentration in one degree rather than boundedness above alone.

The module docstring announces m-pseudo-coherence of a (locally) bounded above object from its cohomology sheaves, and commutation of exact functors and of restriction with cohomology; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/BoundedAboveCohomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.derivedRestrictModulesHomologyIso`, `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_of_homology_aux`, `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_of_homology_of_boundedAbove`, `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_of_homology_of_locally_boundedAbove`, `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_truncGE_of_homology`, `CategoryTheory.Functor.mapDerivedCategoryObjHomologyIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
