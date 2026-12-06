# The stalk functor on sheaves of modules preserves colimits indexed in Type 0

Module `StacksFrontier.Topology.Sheaves.Modules.StalkCokernel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let 𝒪 be a sheaf of rings on a topological space X, everything in one universe u, and x ∈ X. The instance `stalkFunctor_preservesSmallestColimits` says that the stalk functor at x, from sheaves of 𝒪-modules to 𝒪ₓ-modules, preserves colimits of all diagrams whose index category lies in `Type 0`. It is obtained from `stalkFunctor_preservesColimits` (Tag 01AH, in an imported file), which is stated for index categories in universe u, by `preservesSmallestColimits_of_preservesColimits`. Its purpose is that preservation of cokernels, indexed by `WalkingParallelPair`, is then found by instance search, so the stalk of a cokernel is the cokernel of the stalk map.

The module docstring also describes the identification of the stalk of a cokernel and a stalkwise criterion for a map out of a cokernel to be an isomorphism, which this file does not contain.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 4.3.2 | `stalkFunctor_preservesSmallestColimits` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/StalkCokernel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 1 are kept. The 9 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SheafOfModules.isIso_cokernelDesc_iff_forall_bijective_liftQ`, `AlgebraicGeometry.SheafOfModules.isIso_cokernelDesc_iff_forall_bijective_stalk`, `AlgebraicGeometry.SheafOfModules.isIso_cokernelDesc_iff_forall_isIso_stalk`, `AlgebraicGeometry.SheafOfModules.range_stalkMap_le_ker_stalkMap`, `AlgebraicGeometry.SheafOfModules.stalkMap_cokernelDesc`, `AlgebraicGeometry.SheafOfModules.stalkMap_comp_eq_zero`, `AlgebraicGeometry.SheafOfModules.stalkMap_π_comp_stalkObjCokernelIso_hom`, `AlgebraicGeometry.SheafOfModules.stalkMap_π_comp_stalkObjCokernelIso_hom_assoc`, `AlgebraicGeometry.SheafOfModules.stalkObjCokernelIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
