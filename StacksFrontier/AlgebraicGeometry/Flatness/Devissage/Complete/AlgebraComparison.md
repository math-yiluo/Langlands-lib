# Global sections of one-step dévissage data

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.AlgebraComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The four schemes of a one-step dévissage `D : OneStepDevissage f F s` are affine, and the file reads its data on global sections. The results are in the namespace `AlgebraicGeometry.OneStepDevissage` unless named in full.

- `surjective_i_appTop`, `finitePresentation_i_appTop`: the closed immersion `i` gives a surjective ring map of finite presentation.
- `finite_π_appTop`: the finite morphism `π` gives a finite ring map.
- `smooth_g_appTop`, `algebraSmooth_g_appTop`: the smooth morphism `g : Y ⟶ S` gives a smooth ring map; with the algebra structure induced by `g`, `Γ(Y, ⊤)` is a smooth `Γ(S, ⊤)`-algebra.
- `geometricallyIrreducible_specMap_algebraMap`: `Spec` of that algebra map has geometrically irreducible fibres. It comes from `AlgebraicGeometry.geometricallyIrreducible_specMap_appTop`, for any morphism of affine schemes with geometrically irreducible fibres, which uses the instance `AlgebraicGeometry.geometricallyIrreducible_respectsIso` and the identifications of affine schemes with spectra.
- `map_isPrime_g_appTop`: the extension of a prime of `Γ(S, ⊤)` to `Γ(Y, ⊤)` is prime, by smoothness and geometric irreducibility.
- `appTop_over_base`: `f.appTop ≫ i.appTop = g.appTop ≫ π.appTop`.
- `finite_sections_closedModule` (instance): `Γ(G, ⊤)` is a finite `Γ(Z, ⊤)`-module.
- `closedSectionsLinearEquiv`: the isomorphism `F ≅ i_* G` of the dévissage gives a `Γ(X, ⊤)`-linear equivalence of global sections, through `AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv`, which turns an isomorphism of modules into a linear equivalence of sections over any open.

The results on the empty dévissage of the zero module, geometric and ring-theoretic, that the module docstring announces are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/AlgebraComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 13 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.OneStepDevissage.module_pushforward_sections_eq_compHom`, `AlgebraicGeometry.atPointOfPointedChain`, `AlgebraicGeometry.isEmpty_nonemptyCompleteDevissageAt_of_isZero`, `AlgebraicGeometry.isEmpty_oneStepDevissageAt_of_isZero`, `AlgebraicGeometry.nonempty_completeDevissageAt_of_isZero`, `Module.nonempty_completeDevissageAt_of_subsingleton`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
