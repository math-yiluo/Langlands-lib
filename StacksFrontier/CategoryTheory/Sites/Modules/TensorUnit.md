# Tensoring with the structure sheaf

Module `StacksFrontier.CategoryTheory.Sites.Modules.TensorUnit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of commutative rings `R` on a site `C : Type u` with morphisms in `v`, with sections in `max u v` and weak sheafification and `WEqualsLocallyBijective` for abelian groups, the natural isomorphism `sheafTensorUnitNatIso` identifies tensoring a module sheaf on the right with the structure module with the identity; it is the right unitor of the monoidal structure whose tensor product is `sheafTensor`, transported along the equality `sheafTensor_flip_obj_unit_eq`. Assuming further that the tensor bifunctor is additive and has the needed total complexes, applying it degreewise gives `rowComplexUnitIso`, and with the structure module placed in degree zero only the zero-th row contributes to the total complex, giving `tensorComplexUnitIso`.

For a sheaf of rings `S` with sections in an arbitrary universe `w`, `sheafTensorUnitIsoFreeSections` (natural by `sheafTensorUnitIsoFreeSections_naturality`) and `sheafTensorUnitNatIsoFreeSections` give the same unit isomorphism, from the right unitor of presheaves of modules and the sheafification counit. Under `HasSheafify` and the additivity and total-complex hypotheses at this free universe, `rowComplexUnitIsoFreeSections` gives the degreewise one, and `isKFlat_single_unit` shows that the structure module in degree zero is K-flat: tensoring an acyclic complex with it gives an isomorphic acyclic complex, which is the base case criterion of Tag 06YQ.

The module docstring also lists a free-universe form of `tensorComplexUnitIso`; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/TensorUnit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 9 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.isKFlat_single_obj_unit`, `Stacks.SheafOfModules.tensorComplexUnitIsoFreeSections`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
