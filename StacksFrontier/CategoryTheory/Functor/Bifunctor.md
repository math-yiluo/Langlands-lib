# Additivity under exchange of bifunctor arguments

Module `StacksFrontier.CategoryTheory.Functor.Bifunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F : C ⥤ D ⥤ E` be a curried bifunctor. Both results are instances.

- `stacks_flip_additive`: for `D`, `E` preadditive, if `F.obj X` is additive for every object `X` of `C`, then `F.flip` is additive.
- `stacks_flip_obj_additive`: for `C`, `E` preadditive, if `F` is additive, then `F.flip.obj Y` is additive for every object `Y` of `D`.

Both proofs read the additive identities componentwise on natural transformations.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Functor/Bifunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Functor.flip_additive` is `CategoryTheory.Functor.stacks_flip_additive` here; `CategoryTheory.Functor.flip_obj_additive` is `CategoryTheory.Functor.stacks_flip_obj_additive` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
