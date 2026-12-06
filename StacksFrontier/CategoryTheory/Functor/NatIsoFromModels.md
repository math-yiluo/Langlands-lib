# Extending comparisons on models to a natural isomorphism

Module `StacksFrontier.CategoryTheory.Functor.NatIsoFromModels`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`CategoryTheory.NatIso.ofModels` takes functors `F G : C ⥤ D`, a family of models `p : A → C`, isomorphisms `c a : F(p a) ≅ G(p a)` natural for every morphism `p a ⟶ p b`, and a choice `r : C → A` with isomorphisms `e x : p (r x) ≅ x`. It gives a natural isomorphism `F ≅ G` whose component at x transports `c (r x)` along `e x`. Naturality follows by conjugating a morphism `x ⟶ y` by `e x` and `e y`, which gives a morphism between models. The choice r need not be functorial. `ofModels_hom_app_models` shows that the component at a model `p a` is `(c a).hom`, by naturality of c at the morphism `e (p a)` between models.

The module docstring also announces the analogous construction of a natural transformation from a family of morphisms; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Functor/NatIsoFromModels.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `CategoryTheory.NatTrans.ofModels`, `CategoryTheory.NatTrans.ofModels_app_models`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
