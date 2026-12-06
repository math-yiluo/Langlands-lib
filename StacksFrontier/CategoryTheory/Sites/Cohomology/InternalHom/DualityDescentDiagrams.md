# Transport of composition and unit diagrams

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DualityDescentDiagrams`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

These categorical lemmas transport given identities across comparison maps. `inv_comp_eq_of_transport` and `leg_of_inv_comp` recover untransported legs by cancellation of isomorphisms. `bifunctor_target_naturality` pastes a square through a bifunctor contravariant in its first argument and covariant in its second. For a covariant bifunctor, `comp_app_descent` and `assoc_descent` combine the stipulated comparison squares with composition or associativity, using the specified invertible maps.

In a monoidal category, `paste_composition_unit` combines a composition diagram and a right-unit identity. The proof uses naturality of the associator and exchange of the two tensor actions. These are lemmas for pasting supplied diagrams, not existence of duals or of a derived monoidal structure.

The module docstring also lists transports of the composition law along isomorphisms of its target, intermediate object and source; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DualityDescentDiagrams.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 6 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.DualityDescent.app_map_comp_congr`, `Stacks.Cohomology.DualityDescent.transport_middle`, `Stacks.Cohomology.DualityDescent.transport_source`, `Stacks.Cohomology.DualityDescent.transport_target`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
