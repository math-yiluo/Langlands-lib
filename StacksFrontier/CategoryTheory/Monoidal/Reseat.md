# Transport of monoidal structure to a prescribed tensor and unit

Module `StacksFrontier.CategoryTheory.Monoidal.Reseat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a monoidal category C, a bifunctor `T : C ⥤ C ⥤ C` and an object U, `CategoryTheory.MonoidalCategory.reseat e ε` takes `e : curriedTensor C ≅ T` and `ε : 𝟙_ C ≅ U` and puts on C a second monoidal structure whose tensor product is T and whose unit is U by definition (`curriedTensor_reseat`, `tensorUnit_reseat`). `reseatIso e X Y : X ⊗ Y ≅ (T.obj X).obj Y` is the component of e; its naturality gives the whiskering formulas in both directions. `reseat_associator` writes the new associator as the original one conjugated by `reseatIso`. The structure is `Monoidal.induced` along the identity functor, which is monoidal from the new structure to the original (`reseatMonoidal`).

`reseatBraided` and `reseatSymmetric` transfer braiding and symmetry; `reseatMonoidalPreadditive` transfers bilinearity. `reseatClosed` transports the tensor–internal-Hom adjunction using the original internal Hom. `reseatPreservesColimit_tensorLeft` and `reseatPreservesColimit_tensorRight` transport colimit preservation for either tensor variable along the tensor comparison.

The module docstring lists `reseat_braiding` and `reseat_braiding_aux` among the main results; the file has no declarations of these names, and its only statement about the braiding is the construction `reseatBraided`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Monoidal/Reseat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 23 are kept. The 2 left out are not needed by the results for which the extract is made: `CategoryTheory.MonoidalCategory.ihom_reseatClosed`, `CategoryTheory.MonoidalCategory.reseat_associativity`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
