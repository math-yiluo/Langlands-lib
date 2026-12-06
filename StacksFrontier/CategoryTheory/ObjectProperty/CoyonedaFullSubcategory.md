# Compactness in a coproduct-closed full subcategory

Module `StacksFrontier.CategoryTheory.ObjectProperty.CoyonedaFullSubcategory`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `C` be a preadditive category, `P : ObjectProperty C` and `K` an object of `P.FullSubcategory`. `ObjectProperty.preadditiveCoyonedaObjιIso` identifies the additive functor `preadditiveCoyoneda.obj (op K)` with the restriction `P.ι ⋙ preadditiveCoyoneda.obj (op K.obj)` along the inclusion: the inclusion is fully faithful and additive, so it identifies the morphism groups.

`ObjectProperty.preservesColimitsOfShape_discrete_preadditiveCoyoneda_op`: if `C` has coproducts of shape `Discrete α`, `P` is closed under them and `preadditiveCoyoneda.obj (op K.obj)` preserves them, then `preadditiveCoyoneda.obj (op K)` preserves them. The inclusion creates, hence preserves, these coproducts, and the isomorphism above transports the preservation. This is the compactness used for Brown representability (Stacks, Tag 0A8G, as the file cites it).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/ObjectProperty/CoyonedaFullSubcategory.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
