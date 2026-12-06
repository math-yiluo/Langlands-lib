# Ext under tensoring by an invertible module

Module `StacksFrontier.AlgebraicGeometry.Duality.InvertibleTwistExt`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a site with a sheaf of commutative rings 𝒪, weak additive sheafification and weak equivalences given by locally bijective maps, `Stacks.SheafOfModules.Invertible.inverseTensorSelfIso` gives `L⁻¹ ⊗ L ≅ 𝒪` for invertible L, using the tensor-power multiplication isomorphism at the exponents −1 and 1 and the zeroth power. On a scheme, `Stacks.SheafOfModules.Invertible.tensorModuleFunctor` is tensoring on the right by L, as an endofunctor of `X.Modules`; the instances `tensorModuleFunctor_isEquivalence` (Tag 01CS) and `tensorModuleFunctor_additive` make it an additive equivalence.

`AlgebraicGeometry.extTensorInvertibleAddEquiv` is an additive equivalence identifying Ext in every integer degree with Ext after applying the induced derived functor to both arguments, for any model `HasDerivedCategory.{w}` of D(𝒪_X); it is `DerivedCategory.Ext.mapAddEquiv` for this equivalence. `AlgebraicGeometry.zExtTensorInvertibleAddEquiv` gives the comparison for the integer-indexed Ext of module sheaves, by `Abelian.zExt.mapAddEquiv`. `AlgebraicGeometry.zExtInverseTensorAddEquiv` specializes the first argument to L⁻¹, identifies its twist with the unit by `inverseTensorSelfIso`, and obtains `Ext^i(L⁻¹, G) ≅ Ext^i(𝒪_X, G ⊗ L)` as additive groups. In the comparison with arbitrary first argument both arguments are twisted, not only one. The module docstring also announces the natural cancellation (ℳ ⊗ L) ⊗ L⁻¹ ≅ ℳ, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/InvertibleTwistExt.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 7 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.Invertible.tensorInverseCancelIso`, `Stacks.SheafOfModules.Invertible.tensorInverseCancelNatIso`, `Stacks.SheafOfModules.Invertible.tensorModuleFunctor_obj`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
