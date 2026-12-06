# Extending quasi-coherent morphisms and submodules

Module `StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.QuasiCoherentExtension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `j : U ⟶ X` be a quasi-compact open immersion, `F` a quasi-coherent module on `X` and `G` a quasi-coherent module on `U`. `exists_quasicoherent_extension` extends a morphism `φ : G ⟶ F|_U` to a morphism `ψ : H ⟶ F` with `H` quasi-coherent and an isomorphism `e : H|_U ≅ G` such that `e.hom ≫ φ` is the restriction of `ψ`. The proof takes for `H` the graph kernel in `F ⊞ j_*G` and for `ψ` its projection to `F`; the restriction of the graph kernel is identified with `G`, and the restriction–pullback comparison gives the stated isomorphism on the open.

When `φ` is the inclusion of a quasi-coherent subobject, the graph projection is monic, giving `exists_quasicoherentSubobject_restrict`: a quasi-coherent subobject of `F` whose restriction is isomorphic to `G` compatibly with the inclusions. `isQuasicoherent_of_restrict_isAffineOpen` records that a module whose restriction to every affine open is quasi-coherent is quasi-coherent. The extensions are not claimed finite type or unique. The graph kernel and its properties, listed in the module docstring, are imported from `StacksFrontier.AlgebraicGeometry.QuasiCoherent.Extend.GraphKernel`, not declared here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01PE](https://stacks.math.columbia.edu/tag/01PE) | `exists_quasicoherent_extension` | extend_quasicoherent_morphism |
| [01PE](https://stacks.math.columbia.edu/tag/01PE) | `exists_quasicoherentSubobject_restrict` | extend_quasicoherent_subsheaf |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/QuasiCoherentExtension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.standardGraphKernelIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
