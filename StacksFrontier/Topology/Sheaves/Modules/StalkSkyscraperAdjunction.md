# The stalk functor on sheaves of modules is left adjoint to the skyscraper functor

Module `StacksFrontier.Topology.Sheaves.Modules.StalkSkyscraperAdjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a sheaf of rings on a topological space X, everything in one universe u, and x ∈ X. Write i_{x,*} for the skyscraper functor `skyscraperFunctor O x` from Oₓ-modules to sheaves of O-modules, whose sections over U are the functions from the proposition x ∈ U to the module. The file proves that taking the stalk at x is left adjoint to i_{x,*}.

## Main definitions and results

- `stalkSkyscraperHomEquiv O x M N`: for a sheaf of O-modules M and an Oₓ-module N, a bijection between Oₓ-linear maps Mₓ → N and morphisms M → i_{x,*}N of sheaves of O-modules.
- `stalkSkyscraperAdjunction O x`: the adjunction `stalkFunctor O x ⊣ skyscraperFunctor O x`, built from this bijection.

In one direction, `stalkSkyscraperUp` sends g : Mₓ → N to the morphism whose component over U takes a section s and a proof that x ∈ U to g applied to the germ of s at x (`stalkSkyscraperUp_val_app_apply`); `stalkSkyscraperUpAb` is the underlying morphism of presheaves of abelian groups, and compatibility with scalars comes from the germ map being semilinear and O(U) acting on the skyscraper through the germ. In the other direction, `stalkSkyscraperDown` sends φ : M → i_{x,*}N to its map on stalks at x followed by the isomorphism of the stalk of i_{x,*}N at x with N, so no colimit has to be described by hand.

Both round trips (`stalkSkyscraperUp_down`, `stalkSkyscraperDown_up`) rest on `germ_skyscraperStalkIsoObj_hom`: the germ at x of a section t of i_{x,*}N over an open U containing x corresponds to the value of t. This holds because the domain of t has at most one element, so t is the constant function at its value (`skyscraper_eq_const`). From it, `stalkSkyscraperDown_germ` computes the down map on germs, and every element of the stalk is a germ. The naturality conditions of the adjunction are `stalkSkyscraperUp_naturality_right`, which holds by definition, and `stalkSkyscraperDown_naturality_left`, which is functoriality of taking stalks.

## Watch for

The module structure on the skyscraper sheaf is a local instance, made active in this file. The docstring cites Tags 009A and 0098.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/StalkSkyscraperAdjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 13 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SheafOfModules.skyscraperFunctor_isRightAdjoint`, `AlgebraicGeometry.SheafOfModules.stalkFunctor_isLeftAdjoint`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
