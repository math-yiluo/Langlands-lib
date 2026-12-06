# Cohomology detects maps between single-degree objects

Module `StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegreeHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In an abelian category with a chosen derived category, `bijective_homologyFunctor_map` identifies Hom(Y,Z) with Hom(Hᵃ(Y),Hᵃ(Z)) if both objects are in D≤ᵃ and D≥ᵃ. It replaces both by stalks in degree a and uses full faithfulness of the stalk functor and the identification of its degree-a cohomology. `bijective_map_of_iso` is the underlying transport of bijectivity of a functor on a Hom set along isomorphisms of its two arguments. Both concentration hypotheses are required for this formulation. The module docstring also mentions a natural identification of a family of such objects with the stalks of their cohomology; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/SingleDegreeHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `DerivedCategory.homOfHomologyMap`, `DerivedCategory.homologyFunctor_map_homOfHomologyMap`, `DerivedCategory.homologyFunctor_map_isoCompSingleFunctorOfIsLEOfIsGE_hom_app`, `DerivedCategory.isoCompSingleFunctorOfIsLEOfIsGE`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
