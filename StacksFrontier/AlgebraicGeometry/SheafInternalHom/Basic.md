# The monoidal tensor product for sheaves of modules

Module `StacksFrontier.AlgebraicGeometry.SheafInternalHom.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `𝒪` be a presheaf of commutative rings on a site `(C, J)` whose underlying presheaf of rings is a sheaf, and assume weak sheafification of abelian presheaves and `J.WEqualsLocallyBijective`. `W_whiskerLeft`: tensoring on the left with a fixed presheaf of modules preserves local isomorphisms; it follows from the right-whiskering result of another file and the braiding of presheaves of modules. Hence `localIso`, the morphisms of presheaves of modules inverted by sheafification, is a monoidal class (`isMonoidal_localIso`, a local instance), and sheafification is a localization functor at it (`isLocalization_sheafify`).

`monoidalCategory` and `braidedCategory` are the monoidal and braided structures on sheaves of `𝒪`-modules obtained by localizing those of presheaves of modules; `sheafifyMonoidal` makes sheafification a monoidal functor. `tensorSheafifyIso` compares sheafification of the sectionwise tensor product with the sheaf tensor product, `sheafifyCounitIso` says that sheafifying a sheaf returns it, and `tensorLeftIso` identifies tensoring by a fixed sheaf with `Stacks.SheafOfModules.Tensor.sheafTensor`: forget, tensor sectionwise, sheafify. All structures are definitions, not instances. `schemeMonoidalCategory` specializes the monoidal structure to `X.Modules` for a scheme `X`, using `isSheaf_structureRingPresheaf`.

The module docstring also announces the symmetric structure, the internal Hom and its identification, and colimit preservation by tensoring; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SheafInternalHom/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 12 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.SheafInternalHom.ihom_obj`, `Stacks.SheafInternalHom.isSheaf_ihom`, `Stacks.SheafInternalHom.monoidalClosed`, `Stacks.SheafInternalHom.monoidalClosedOfInternalHom`, `Stacks.SheafInternalHom.preservesColimitsOfSize_tensorLeft`, `Stacks.SheafInternalHom.presheafMonoidalClosed`, `Stacks.SheafInternalHom.schemeMonoidalClosed`, `Stacks.SheafInternalHom.structureSheaf_eq_ringCatSheaf`, `Stacks.SheafInternalHom.symmetricCategory`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
