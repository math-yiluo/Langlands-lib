# Maps between right derived values and invariance under weak equivalences

Module `StacksFrontier.CategoryTheory.Functor.Derived.Morphisms`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `S` have a left calculus of fractions. `StacksDerivedFunctor.main_RF_map_of_leftCalculus`: if `cX` is a right derived value of `F` at X, then for any cocone `cY` on the diagram at Y a morphism f : X → Y induces a unique φ : `cX.pt ⟶ cY.pt` with `cX.ι.app s ≫ φ = F.map f' ≫ cY.ι.app s'` for every square `f ≫ s' = s ≫ f'` with s, s′ in S. Completing f and an index arrow out of X to an Ore square (`exists_ore_square_left`) gives φ; common refinements and equalization make the formula independent of the chosen square (`indep_RF`), and the splitting of the value at X gives uniqueness. `StacksDerivedFunctor.rightDerivedMap` is this φ, for values at X and Y; its defining property and uniqueness are those of `main_RF_map_of_leftCalculus`, since the two lemmas named in the note of its table row are not in the file.

`Functor.exists_isRightDerivedValueAt_iff_and_isIso_of_mem`: for s : X → Y in the class, a right derived value exists at X if and only if one exists at Y, and for values c at X and d at Y there is an isomorphism `c.pt ⟶ d.pt` compatible with the legs along every square `a.hom ≫ f = s ≫ b.hom`. Restricting a value at X along precomposition with s, and transporting a value at Y back to X, give the two implications; two values of the same diagram are isomorphic, which gives the isomorphism.

The module docstrings also announce the dual statements for left derived values and the everywhere-definedness criterion of Tag 05T1; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05SA](https://stacks.math.columbia.edu/tag/05SA) | `rightDerivedMap` | (1), the morphism itself; `rightDerivedMap_spec` is its defining property and `rightDerivedMap_unique` is its uniqueness |
| [05SB](https://stacks.math.columbia.edu/tag/05SB) | `Functor.exists_isRightDerivedValueAt_iff_and_isIso_of_mem` | (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Functor/Derived/Morphisms.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 58 declarations of the source file 26 are kept. The 32 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
