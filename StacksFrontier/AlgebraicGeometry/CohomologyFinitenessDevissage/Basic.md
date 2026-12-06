# Cohomological finiteness over a field by dévissage

Module `StacksFrontier.AlgebraicGeometry.CohomologyFinitenessDevissage.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field `k` and a morphism `f : X ⟶ Spec k`, `cohomologyOverField k f G n` is the cohomology `Hⁿ(X, G)` as a `k`-vector space. Let `S` be a short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of modules on `X`. `forall_finiteDimensional_cohomologyOverField_twoOutOfThree` shows that if the cohomology of two of the three terms is finite-dimensional in every degree, so is that of the third. Nothing is assumed of `f` or of the modules, coherence included.

The degreewise steps come from the long exact sequence `exists_cohomologyOverField_longExactSequence`. `finiteDimensional_cohomologyOverField_three_of_shortExact` gets `Hⁿ(F₃)` from `Hⁿ(F₂)` and `Hⁿ⁺¹(F₁)`. `finiteDimensional_cohomologyOverField_one_of_shortExact_zero` gets `H⁰(F₁)` from `H⁰(F₂)`, through the injection `H⁰(F₁) ↪ H⁰(F₂)`. `finiteDimensional_cohomologyOverField_one_of_shortExact_succ` gets `Hⁿ⁺¹(F₁)` from `Hⁿ(F₃)` and `Hⁿ⁺¹(F₂)`. The middle term is the imported `finiteDimensional_cohomologyOverField_of_shortExact`, from `Hⁿ(F₁)` and `Hⁿ(F₃)`.

`forall_finiteDimensional_cohomologyOverField_of_devissage` concludes that `Hⁿ(X, G)` is finite-dimensional for every coherent `G` and every `n`. It takes three hypotheses: a dévissage principle `hdev`, in the shape of Tag 01YH, for an arbitrary property `P` of modules on `X`; finiteness in every degree for the structure sheaf `SheafOfModules.unit X.ringCatSheaf`; and finiteness for every coherent `G` whose support `SheafOfModules.supp G` lies in a closed subset other than `X`. It applies `hdev` to the property "coherent implies finite-dimensional cohomology in every degree", whose two-out-of-three step is the theorem above. This is the conclusion of Tag 02O6 over a field, but the dévissage and the two base cases are hypotheses, not proved, and the file attaches no Stacks tag.

The module docstring also announces finiteness above the vanishing degree of a proper `f`, in two forms, and the conclusion for a finite locally free module on a curve; none of them is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CohomologyFinitenessDevissage/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 5 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_forall_finiteDimensional_cohomologyOverField_of_forall_lt_of_isProper`, `AlgebraicGeometry.exists_forall_finiteDimensional_cohomologyOverField_of_le_of_isProper`, `AlgebraicGeometry.forall_finiteDimensional_cohomologyOverField_of_isFiniteLocallyFreeOfRank_of_devissage`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
