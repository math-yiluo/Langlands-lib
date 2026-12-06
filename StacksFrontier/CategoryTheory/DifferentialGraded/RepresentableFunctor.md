# The representable differential graded functor

Module `StacksFrontier.CategoryTheory.DifferentialGraded.RepresentableFunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Fix an object x. The assignment y ↦ Hom(x,y), valued in right differential graded modules over the endomorphism algebra of x, is a differential graded functor, `representableDGFunctor`. For a homogeneous morphism y → z, its image is postcomposition on the graded Hom modules from x (`repPostcomp`). The map has the same degree as the morphism and commutes with the right action by associativity (`repPostcomp_repActionLinear`); as a homogeneous morphism of differential graded modules it is `repPostcompHomogeneousMap`.

The Hom differential and the differential on homogeneous module maps are compatible by the graded Leibniz identity. Composition and identities are checked on the direct-sum generators, then extended by additivity. `representableDGFunctor_obj`, `representableDGFunctor_map` and `representableDGFunctor_map_val` record that the functor sends `y` to `representableModule A x y` and a morphism to postcomposition with it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/DifferentialGraded/RepresentableFunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
