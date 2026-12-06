# A monoidal structure on sheaves of modules with the sheafified tensor product

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalSheafTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of commutative rings on a site `(C, J)` and `Mod(O)` the category of sheaves of modules over `O = Tensor.ringSheaf R`. The localized monoidal structure `SheafOfModules.stacksMonoidalCategory` has as tensor product a localized bifunctor, not the bifunctor `Tensor.sheafTensor R : (ℱ, 𝒢) ↦ (ℱ ⊗_pre 𝒢)^#`. The file constructs a natural isomorphism between the two and transfers the structure, so that the new tensor product is `sheafTensor R` and the new unit is `SheafOfModules.unit`, as recorded by the corresponding comparison equalities. It also shows `Mod(O)` is monoidal closed and that the tensor product commutes with colimits.

## Main definitions and results

- `SheafOfModules.stacksSheafifyCounitIso` (for any sheaf of rings) and `counitIso`: the counit isomorphism `(ℱ^♭)^# ≅ ℱ`, with naturality lemmas.
- `sheafTensorIso`, `sheafTensorNatIso`: `ℱ ⊗ 𝒢 ≅ (ℱ^♭ ⊗ 𝒢^♭)^#`, natural in both variables, and the bifunctor isomorphism `curriedTensor ≅ sheafTensor R`; `unitIso`: the unit is isomorphic to `SheafOfModules.unit`.
- `monoidalCategorySheafTensor` and `symmetricCategorySheafTensor`: the transferred symmetric monoidal structure. `curriedTensor_sheafTensor` and `tensorUnit_sheafTensor` record its tensor product and unit.
- `monoidalPreadditiveRingSheaf` (instance, for the localized structure) and `monoidalPreadditiveSheafTensor`: the tensor product is additive in each variable.
- `stacksMonoidalClosed`: `Mod(O)` is monoidal closed, by Day's reflection theorem applied to the closed structure on presheaves of modules; `monoidalClosedSheafTensor` for the transferred structure.
- Instances `preservesColimitsOfSize_sheafTensor_obj`, `preservesColimitsOfSize_sheafTensor_flip_obj`, `preservesColimit_tensorRight_sheafTensor`: `ℱ ⊗ -` and `- ⊗ 𝒢` preserve colimits.

The definition `fullyFaithfulForgetCompRestrictScalars` identifies forgetting to presheaves, with restriction of scalars along the identity, as a fully faithful functor.

## Proof

The isomorphism combines the monoidality of sheafification with the counit of the sheafification adjunction, which is an isomorphism because sheaves of modules form a reflective subcategory.

## Points to watch

- Two monoidal structures on `Mod(O)` coexist; the transferred one is passed explicitly and is not an instance. The module docstring uses the source library's names for `stacksSheafifyCounitIso` and `stacksMonoidalCategory`.
- The module universe equals the ring universe. The additivity results assume `HasBinaryBiproducts` for `Mod(O)`, since only `HasWeakSheafify` is assumed. The closed structure and the colimit statements need the universe `max u v w` (or `max u v` for the last instance), because the presheaf internal hom lives there.
- `HasWeakSheafify J AddCommGrpCat` and `J.WEqualsLocallyBijective AddCommGrpCat` are assumed throughout.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/MonoidalSheafTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `SheafOfModules.monoidalClosed` is `SheafOfModules.stacksMonoidalClosed` here; `SheafOfModules.sheafifyCounitIso` is `SheafOfModules.stacksSheafifyCounitIso` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
