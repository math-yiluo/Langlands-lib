# Two characterizations of invertible sheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleEquivalence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of commutative rings `𝒪` on a site `(C, J)`, assume weak sheafification of abelian groups and that the weak equivalences of abelian-group presheaves are the locally bijective maps. For a sheaf L of `𝒪`-modules, `Stacks.SheafOfModules.isInvertible_iff_monoidalIsInvertible` identifies the condition that tensoring by L is an equivalence with the existence of a two-sided tensor inverse M, with `L ⊗ M ≅ 𝒪` and `M ⊗ L ≅ 𝒪`.

`tensorLeftFunctorIsoTensorLeft` identifies the functor obtained by tensoring underlying presheaves and then sheafifying with left tensoring in the sheaf monoidal category, using the monoidality of sheafification and the sheafification isomorphism for a sheaf. `isEquivalence_tensorLeft_iff` transports equivalence along this identification. `isInvertible_of_hasInverse` uses left tensoring by M as a quasi-inverse; `hasInverse_of_isInvertible` applies the converse monoidal criterion to the equivalence given by left tensoring by L.

In `CategoryTheory.MonoidalCategory`, `HasInverse.ofBraided` turns `X ⊗ Y ≅ 𝟙_ C` into a two-sided inverse by composing the braiding `Y ⊗ X ≅ X ⊗ Y` with the given isomorphism. `HasInverse.map` transports both isomorphisms under a monoidal functor using its tensor and unit isomorphisms, and `IsInvertible.map` gives the corresponding existence statement. The module docstring also announces that an invertible sheaf of modules is flat, that `G ↦ (G ⊗ L)^#` and `G ↦ (L ⊗ G)^#` are isomorphic, and a statement that in a braided category the single isomorphism `X ⊗ Y ≅ 𝟙_ C` gives `IsInvertible X`; none of these is in this file, which has only the data form `HasInverse.ofBraided` of the last.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleEquivalence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 9 are kept. The 3 left out are not needed by the results for which the extract is made: `CategoryTheory.MonoidalCategory.isInvertible_of_tensorIsoUnit`, `Stacks.SheafOfModules.isFlat_of_isInvertible_ringedSite`, `Stacks.SheafOfModules.sheafTensorRightIsoTensorLeftFunctor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
