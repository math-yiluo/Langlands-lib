# Coproduct and fibre constructions for sheaves on a slice

Module `StacksFrontier.CategoryTheory.Sites.Localization.SheavesOverRepresentable`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For presheaves of sets `F` and `A` on `C` (valued in `Type v`, `v` the morphism universe), `ρ : h_U ⟶ A` and `φ : F ⟶ A`, `OverShriek.fiber ρ φ` assigns to `a : X ⟶ U` the set of `s ∈ F(X)` with `φ(s) = ρ(a)`. `fiberι` includes it into the restriction of `F` to `C/U`, and `fiberFunctor` makes the construction a functor on presheaves over `A`. `isSheaf_fiber` shows that `fiber ρ φ` is a sheaf for any topology on `C/U` for which the restriction of `F` is a sheaf and the restriction of `A` is separated: glue in `F`, then use separatedness to verify the defining equation.

In the other direction, `presheafFunctorToOver` sends a presheaf `G` on `C/U` to the coproduct presheaf `V ↦ ∐_{φ : V ⟶ U} G(V →φ U)` with the map `presheafToYoneda` to `h_U` that keeps the index `φ`. With weak sheafification on `C`, `sheafFunctorToOver` sheafifies this map, and `sheafFiberFunctor` takes the fibre over the sheafification map `h_U ⟶ h_U^#`, a sheaf by `isSheaf_sheafFiberUnderlying`. Assuming moreover `J.WEqualsLocallyBijective (Type v)`, `sheafUnitIso` is an isomorphism `𝟭 ≅ sheafFunctorToOver ⋙ sheafFiberFunctor` on sheaves on `C/U`. Its components `sheafUnitApp` send `s` over `(X, a)` to the image of `(a, s)` in the sheafification; they are locally surjective (lift through sheafification, then make the index agree with `a` on a refinement) and locally injective, hence isomorphisms. No counit and no equivalence of categories is in the file, although the module docstring announces the equivalence `Sh(C/U) ≌ Sh(C)/h_U^#` of Stacks 00Y1 and the identification with the lower shriek.

Reference: Stacks Tag [00Y1](https://stacks.math.columbia.edu/tag/00Y1).

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 I 1.4 | `fiberFunctor` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Localization/SheavesOverRepresentable.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 42 declarations of the source file 18 are kept. The 24 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
