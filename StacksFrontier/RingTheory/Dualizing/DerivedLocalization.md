# Derived scalar extension along a localization

Module `StacksFrontier.RingTheory.Dualizing.DerivedLocalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring and `T` a submonoid.

- `Dualizing.extendScalarsTensorIso`: for an `R`-algebra `S`, extension of scalars along `algebraMap R S` sends `M` to `S ⊗[R] M`; `extendScalarsTensorIso_hom_tmul` says it sends `s ⊗ₜ m` to `s ⊗ₜ m`.
- `Dualizing.extendScalarsIsoLocalizedModuleFunctor`: extension of scalars along `R → T⁻¹R` is isomorphic, as a functor, to localization of modules at `T`, via the base-change description of the localized module.
- `Dualizing.localizationDerivedNatIso`: any model `D` of the total left derived extension of scalars along `R → T⁻¹R` (for arbitrary chosen derived categories) is isomorphic to the functor induced on derived categories by localization of modules. Since `T⁻¹R` is flat over `R`, extension of scalars is exact, so its induced functor is a left derived functor, and left derived functors are unique up to isomorphism.
- `Dualizing.localizationDerivedIso`: that isomorphism at an object `K`.

The module docstring also lists a naturality statement for `localizationDerivedIso`, which the file does not hold; the isomorphism is a component of `localizationDerivedNatIso`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DerivedLocalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Dualizing.localizationDerivedIso_naturality`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
