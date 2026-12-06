# Bifunctor totalization and its cochain shifts

Module `StacksFrontier.Algebra.Homology.MapBifunctorReg`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

This file has no new mathematics. For a bifunctor F preserving zero morphisms in each variable, with preadditive target and a total complex shape, `HasMapBifunctorReg`, `mapBifunctorReg` and `mapBifunctorMapReg` are copies of Mathlib's `HasMapBifunctor`, `mapBifunctor` and `mapBifunctorMap`, declared as reducible definitions instead of abbreviations. The elaborator, instance search and `simp` see through them as before, while the Lean kernel compares the arguments of two copies before unfolding them; the stated purpose is to keep the kernel from unfolding the tensor product of sheaves of modules and its sheafification.

If totalizations exist for every pair, `map₂HomologicalComplexReg` assembles these into a bifunctor, with maps given by the totalization maps with an identity in the other argument. For additive F on ℤ-indexed cochain complexes, the instances `map₂HomologicalComplexReg_obj_commShift`, `map₂HomologicalComplexReg_flip_obj_commShift` and `map₂HomologicalComplexReg_commShift₂Int` carry over Mathlib's shift structures of `Functor.map₂CochainComplex`; no new choice of shift signs is made. Since the copy is a different constant, instance search does not find Mathlib's other instances for it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/MapBifunctorReg.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 10 are kept. The 2 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.map₂HomologicalComplexReg_flip_map_commShift`, `CategoryTheory.Functor.map₂HomologicalComplexReg_map_commShift`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
