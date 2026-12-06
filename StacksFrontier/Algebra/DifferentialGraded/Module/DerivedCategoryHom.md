# Morphisms from and into objects orthogonal to acyclic DG modules

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a DG algebra A over a commutative ring, with the ring, algebra and modules in one universe, write Q for the localization functor from the homotopy category K(A) of right DG A-modules to the derived category, at the class `quasiIsomorphisms' A`. `DifferentialGradedModule.bijective_q_map_of_leftOrthogonal` shows that Q is bijective from Hom(X, Y) to Hom(Q X, Q Y) when X is left orthogonal to the acyclic objects; `bijective_q_map_of_rightOrthogonal` shows it when Y is right orthogonal. In each case the other object is arbitrary.

The proof identifies the quasi-isomorphisms with the class `trW` of the acyclic objects (`isLocalization_q_acyclic_trW`) and applies Mathlib's orthogonality criterion. `isIso_q_map_toHomotopyCategory_map` also shows that Q inverts the homotopy class of a DG map whose underlying cochain map is a quasi-isomorphism. The module docstring also describes the computation of Hom through property-(P) and property-(I) resolutions (Tag 09KY); it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedCategoryHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 4 are kept. The 4 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.bijective_q_map_of_propertyI`, `DifferentialGradedModule.bijective_q_map_of_propertyP`, `DifferentialGradedModule.exists_homEquiv_of_propertyIResolution`, `DifferentialGradedModule.exists_homEquiv_of_propertyPResolution`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
