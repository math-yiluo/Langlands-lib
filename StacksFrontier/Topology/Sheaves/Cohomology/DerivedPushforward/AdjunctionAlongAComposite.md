# The derived adjunction along a composite of ringed spaces

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.AdjunctionAlongAComposite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y and g : Y ⟶ Z be morphisms of ringed spaces (`RingedSpace.{u, u}`), with standard models of the derived categories (a local instance). The file compares the adjunctions `derivedAdjunction` for f, g and f ≫ g.

- `derivedPushforwardCompIso`: an isomorphism Rf_* ⋙ Rg_* ≅ R(f ≫ g)_*, with no hypothesis. The composite adjunction Lg^* ⋙ Lf^* ⊣ Rf_* ⋙ Rg_*, transported along `derivedPullbackCompIsoCanonical`, makes Rf_* ⋙ Rg_* right adjoint to L(f ≫ g)^*; the isomorphism is the uniqueness isomorphism of right adjoints.
- `derivedAdjunction_comp`: the composite adjunction transported along both composition isomorphisms equals `derivedAdjunction (f ≫ g)`.
- `derivedAdjunction_comp_homEquiv`: transposing φ : L(f ≫ g)^*M ⟶ K successively under the adjunctions for f and g, with the composition isomorphisms inserted, gives its transpose for f ≫ g.

The module docstring also announces a formula for the counit, not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/AdjunctionAlongAComposite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction_comp_counit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
