# Injectivity of maps on stalks

Module `StacksFrontier.AlgebraicGeometry.Modules.StalkMono`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In `AlgebraicGeometry.Scheme.Modules`, `stacks_injective_stalkLinearMap_of_mono` proves injectivity of the stalk map at each point for a monomorphism of modules, since the stalk functor preserves monomorphisms and these are injective in modules. `injective_stalkLinearMap_of_retraction` also gives injectivity when the map has a retraction, by taking the left inverse on stalks. `injective_stalkLinearMap_comp` gives injectivity for the composite at a point where both stalk maps are injective, by functoriality. The bijectivity off the support of the cokernel and the stalk computations for cokernel projections and kernel inclusions, which the module docstring announces, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/StalkMono.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 3 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.bijective_stalkLinearMap_of_notMem_supp_cokernel`, `AlgebraicGeometry.Scheme.Modules.mono_of_right_cancellation`, `AlgebraicGeometry.Scheme.Modules.mono_stalkFunctor_map_cokernel_π`, `AlgebraicGeometry.Scheme.Modules.stalkFunctor_map_kernel_ι_eq_zero`, `AlgebraicGeometry.Scheme.Modules.stalkLinearMap_eq_zero_iff`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.Modules.injective_stalkLinearMap_of_mono` is `AlgebraicGeometry.Scheme.Modules.stacks_injective_stalkLinearMap_of_mono` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
