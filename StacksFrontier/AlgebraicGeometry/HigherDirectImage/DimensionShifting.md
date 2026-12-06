# Dimension shifting for higher direct images

Module `StacksFrontier.AlgebraicGeometry.HigherDirectImage.DimensionShifting`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.AlgebraicGeometry.HigherDirectImage.pushforwardDeltaFunctor` makes the ℕ-indexed right-derived functors of direct image along `f : X ⟶ Y` a cohomological δ-functor, whose degree-q functor is `(Scheme.Modules.pushforward f).rightDerived q` by definition (`pushforwardDeltaFunctor_functor`). In a short exact sequence of modules, suppose the middle term has zero direct images in degrees q and q+1. Exactness makes the connecting map from degree q of the quotient to degree q+1 of the subobject both monic and epic, hence invertible: this is `Stacks.DeltaFunctorShift.isIso_δ_of_isZero` for any δ-functor between abelian categories, and `isIso_pushforwardδ` at the direct images. The isomorphism `rightDerivedShiftIso` packages this map. Vanishing of the entire middle-term cohomology is not required. The same isomorphism in the ℤ-indexing of `rightDerivedPlus`, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/HigherDirectImage/DimensionShifting.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.HigherDirectImage.rightDerivedPlusShiftIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
