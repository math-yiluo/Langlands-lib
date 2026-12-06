# Flatness of the structure module and the kernel of its identity

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.TorAmplitude.FlatRepresentative`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site with `AddCommGrpCat` sheafification and `WEqualsLocallyBijective`, the theorem `isFlat_unit` shows that the structure sheaf, regarded as a module over itself, is flat: by the unit law `sheafTensorUnitNatIsoFreeSections`, tensoring with it is isomorphic to the identity functor, which is exact. The theorem `isFlat_kernel_id_unit` proves flatness of the kernel of the identity of the structure sheaf (a zero module): it is the left term of the short exact sequence 0 → ker → O → O → 0 whose second map is the identity, and the two-out-of-three property of Stacks 03EY (2) applies since the other two terms are flat.

The module docstring announces the characterization of Tor amplitude in [a, b] by flat representatives concentrated in [a, b] (Stacks 08G1) and its supporting lemmas; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/FlatRepresentative.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 2 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.DerivedTensorProduct.exists_flatRepresentative_of_hasTorAmplitude`, `Stacks.SheafOfModules.DerivedTensorProduct.hasTorAmplitude_iff_exists_flatRepresentative`, `Stacks.SheafOfModules.DerivedTensorProduct.hasTorAmplitude_of_flatRepresentative`, `Stacks.SheafOfModules.DerivedTensorProduct.isFlat_of_isZero`, `Stacks.SheafOfModules.DerivedTensorProduct.isGE_of_hasTorAmplitude`, `Stacks.SheafOfModules.DerivedTensorProduct.isLE_of_hasTorAmplitude`, `Stacks.SheafOfModules.DerivedTensorProduct.isZero_homology_of_hasTorAmplitude`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
