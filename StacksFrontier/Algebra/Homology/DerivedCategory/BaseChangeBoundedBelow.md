# Right acyclicity for an exact functor

Module `StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `CategoryTheory.Functor.rightAcyclic_of_exact` says that, for an exact additive functor F : A ⥤ B between abelian categories with A having enough injectives, every object of A is right acyclic for F in the bounded-below derived setting (the library's `stacksRightAcyclic`). Exactness gives invertibility of the unit comparing the ordinary induced functor with its chosen right derived functor. The right-derived universal property identifies this unit with the total right-derived unit up to isomorphism, giving acyclicity at each degree-zero object. The module docstring also describes the bounded-below base-change isomorphism and the identification of the right derived functor of an exact functor with the induced functor; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/BaseChangeBoundedBelow.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus`, `Stacks.Cohomology.BoundedBelowComplexes.derivedBaseChangePlusIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
