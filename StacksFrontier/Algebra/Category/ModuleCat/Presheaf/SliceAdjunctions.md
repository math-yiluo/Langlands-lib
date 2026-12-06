# Restriction of presheaves of modules to a slice category and its two adjoints

Module `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.SliceAdjunctions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O` be a presheaf of rings on a category `C`, and fix `U ∈ C`. In `Stacks.Sites.OverModules`, `overRingPresheaf O U` is the restriction `O_U` to the slice `C/U`, and `restrictionFunctor O U` is restriction of module presheaves along `C/U → C`. It has the following adjoints.

- `extensionFunctor O U` sends a presheaf `M` on the slice to the presheaf with sections at `X` equal to the coproduct of the modules `M(X → U)` over all arrows `X → U`. Its restrictions reindex by precomposition. The adjunction `extensionFunctorAdjunction` identifies maps out of the extension with maps out of its summands, and its unit at an object of the slice is inclusion of the corresponding summand.
- `directImage O U` sends `M` to the presheaf with sections at `X` given by the limit over objects `Y → U` with an arrow `Y → X`, after restricting each term to scalars `O(X)`. The adjunction `restrictionDirectImageAdjunction` sends a map out of a restriction to the compatible cone obtained by composing restriction maps with its components. The inverse reads the projection at the identity of the underlying object. The cone and coproduct universal properties verify the two hom-set bijections.
- `presheafModuleAdjunctionsOver` packages the two adjunctions, giving `j_{U!} ⊣ j_U^* ⊣ j_{U*}`.

The rings need not be commutative. If the object and morphism universes of `C` are `u` and `v` and the module universe is `a`, the individual constructions use `UnivLE.{v,a}` for coproducts and `UnivLE.{max u v,a}` for limits; the package takes `a = max u v m`. The constructions concern presheaves, not sheafified extension by zero. The instance `restriction_isRightAdjoint` records that restriction is a right adjoint, with modules in universe `max u v m`; the module docstring also announces the matching instance that restriction is a left adjoint, which is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03EJ](https://stacks.math.columbia.edu/tag/03EJ) | `restrictionFunctor` | `j_U^* : PMod(O) ⥤ PMod(O_U)` |
| [03EJ](https://stacks.math.columbia.edu/tag/03EJ) | `extensionFunctor` | `j_{U!} : PMod(O_U) ⥤ PMod(O)` |
| [03EJ](https://stacks.math.columbia.edu/tag/03EJ) | `extensionFunctorAdjunction` | `j_{U!}` is left adjoint to `j_U^*` |
| [03EJ](https://stacks.math.columbia.edu/tag/03EJ) | `directImage` | `j_{U*} : PMod(O_U) ⥤ PMod(O)` |
| [03EJ](https://stacks.math.columbia.edu/tag/03EJ) | `restrictionDirectImageAdjunction` | `j_{U*}` is right adjoint to `j_U^*` |
| [03EJ](https://stacks.math.columbia.edu/tag/03EJ) | `presheafModuleAdjunctionsOver` | the adjoint triple `j_{U!} ⊣ j_U^* ⊣ j_{U*}` |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Presheaf/SliceAdjunctions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 66 declarations of the source file 61 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.Sites.OverModules.directImageComparisonIso_hom_apply`, `Stacks.Sites.OverModules.directImageDiagramIso_hom_app`, `Stacks.Sites.OverModules.presheafModuleAdjunctionsOver_directImage`, `Stacks.Sites.OverModules.presheafModuleAdjunctionsOver_extension`, `Stacks.Sites.OverModules.restriction_isLeftAdjoint`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
