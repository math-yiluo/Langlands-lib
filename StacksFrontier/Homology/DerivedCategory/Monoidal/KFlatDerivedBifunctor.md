# Comparing two constructions of the K-flat derived tensor

Module `StacksFrontier.Homology.DerivedCategory.Monoidal.KFlatDerivedBifunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be an abelian monoidal category satisfying the file's additivity and graded-tensor hypotheses, with a braiding on its cochain complexes. `CochainComplex.KFlatMonoidal.kFlatObjects_le_kFlatObjectsLeft`: complexes that are K-flat in the second variable are K-flat in the first; hence, by `exists_kFlatLeft_quasiIso`, K-flat resolutions of all complexes also give the left resolutions used to localize in the first variable.

`derivedTensorSource` is the tensor product of K-flat complexes followed by the localization `kFlatQ` into `D(A)`. Both Mathlib's localized tensor bifunctor `derivedLocalizedTensor` and the derived bifunctor `derivedBifunctor` of the tensor product lift it along `kFlatQ` in each variable (`derivedLocalizedTensorLifting`, `derivedBifunctorLiftingKFlatQ`), so `Localization.lift₂NatIso` gives `derivedLocalizedTensorIso : derivedLocalizedTensor A ≅ derivedBifunctor`, assuming both localizations.

When every complex has a K-flat resolution (`hres`), the curried tensor product of `derivedMonoidal A hres` equals `derivedLocalizedTensor A` by definition (`curriedTensor_derivedMonoidal`), and `derivedMonoidalTensorIso` is the resulting isomorphism from it to `derivedBifunctor`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/Monoidal/KFlatDerivedBifunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
