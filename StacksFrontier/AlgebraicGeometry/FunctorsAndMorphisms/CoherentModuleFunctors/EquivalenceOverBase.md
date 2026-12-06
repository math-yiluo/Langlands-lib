# Tensoring by an invertible module

Module `StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.CoherentModuleFunctors.EquivalenceOverBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module L on a scheme Y, the instance `tensorRightFunctor_isEquivalence` makes − ⊗_{𝒪_Y} L an equivalence on the category of all 𝒪_Y-modules, hence a faithful functor. A criterion comparing it with L ⊗_{𝒪_Y} − reduces the assertion to the equivalence for tensoring by L on the left. The refinement of Tag 0GPK announced in the module docstring, that an equivalence of categories of coherent modules linear over a base ring R comes from an isomorphism of schemes over R, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FunctorsAndMorphisms/CoherentModuleFunctors/EquivalenceOverBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 1 are kept. The 8 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.CoherentModuleFunctors.baseRingToSections_top`, `AlgebraicGeometry.CoherentModuleFunctors.coherentToModules_linear`, `AlgebraicGeometry.CoherentModuleFunctors.eq_comp_of_pullback_baseScalar_unit`, `AlgebraicGeometry.CoherentModuleFunctors.exists_iso_pullbackTensor_over_base`, `AlgebraicGeometry.CoherentModuleFunctors.pullback_baseScalar_unit_of_linear`, `AlgebraicGeometry.CoherentModuleFunctors.ringCatSheaf_map_leTop`, `AlgebraicGeometry.CoherentModuleFunctors.smul_id_eq_baseScalar`, `AlgebraicGeometry.CoherentModuleFunctors.tensorRight_linear`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
