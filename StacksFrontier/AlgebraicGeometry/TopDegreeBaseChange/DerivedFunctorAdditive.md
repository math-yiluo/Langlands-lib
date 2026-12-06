# Additivity and linearity of right derived functors

Module `StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.DerivedFunctorAdditive`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive functor `F : C ⥤ D` between abelian categories, with injective resolutions in `C`, its right derived functors are additive (`Functor.additive_rightDerived`). For `R`-linear categories, an additive `R`-linear functor also has `R`-linear right derived functors (`Functor.linear_rightDerived`).

The functor taking injective resolutions sends a map to the homotopy class of a lift. Sums and scalar multiples of lifts lift the corresponding sums and scalar multiples of original maps. Uniqueness up to homotopy gives additivity and linearity of this first step (`additive_injectiveResolutions`, `linear_injectiveResolutions`). The induced functor on homotopy categories and homology then preserve the structure, yielding the stated instances; the linearity of homology is supplied by `HomologicalComplex.stacks_linear_homologyFunctor` and `HomotopyCategory.linear_homologyFunctor`, with `linear_shortComplexFunctor` and `linear_single` as auxiliary instances.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/DerivedFunctorAdditive.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 8 are kept. The 2 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.additive_rightDerivedToHomotopyCategory`, `CategoryTheory.Functor.linear_rightDerivedToHomotopyCategory`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `HomologicalComplex.linear_homologyFunctor` is `HomologicalComplex.stacks_linear_homologyFunctor` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
