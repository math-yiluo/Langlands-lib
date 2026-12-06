# Degree-zero pseudo-coherence from local epimorphisms

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.StructureSheafDegreeZero`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A module sheaf on a ringed space, placed in degree zero, is 0-pseudo-coherent if locally it admits an epimorphism from a direct summand of a finite free module. The corresponding source complex is strictly perfect. The map of complexes gives zero cohomology on both sides above degree zero and an epimorphism on degree-zero cohomology.

`isPseudoCoherentComplexFrom_single_zero_of_exists_epi` proves this for the complex and `isPseudoCoherentFrom_singleFunctor_zero_of_exists_epi` for the derived object it represents. These claims concern degree zero, not pseudo-coherence in every degree. The derived version assumes `HasDerivedCategory` for the category of `𝒪_X`-modules.

Two auxiliary lemmas enter the proof: `HomologicalComplex.epi_homologyMap_single_map` (an epimorphism placed in degree `j` induces an epimorphism on degree-`j` homology) and `StrictlyPerfect.isStrictlyPerfect_single` (a direct summand of a finite free module placed in one degree is strictly perfect). The file also proves `StrictlyPerfect.isDirectSummandOfFiniteFree_structureModule`: `𝒪_X` is a direct summand of a finite free module.

The module docstring announces results that are not in the file: the relative `0`-pseudo-coherence of `𝒪_X` for a morphism locally of finite type, the epimorphy of the comorphism of a closed immersion, and the reductions concerning Stacks 067Y.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/StructureSheafDegreeZero.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 5 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_singleFunctor_zero_of_epi`, `AlgebraicGeometry.Scheme.Hom.isModulePseudoCoherentFrom_unit_zero`, `AlgebraicGeometry.Scheme.Modules.epi_unitToPushforwardObjUnit`, `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFromAfterPushforward_singleFunctor_unit_zero`, `AlgebraicGeometry.pseudoCoherent_iff_isModulePseudoCoherent_of_neg`, `AlgebraicGeometry.relativeStructureSheafComparisonAt_zero`, `AlgebraicGeometry.relativeStructureSheafComparison_of_neg`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
