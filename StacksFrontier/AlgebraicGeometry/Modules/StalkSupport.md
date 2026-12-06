# Stalk surjectivity and support of the cokernel

Module `StacksFrontier.AlgebraicGeometry.Modules.StalkSupport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an 𝒪_X-module F, `notMem_supp_iff_isZero_stalk` identifies absence from the support with vanishing of F_x. `surjective_stalkLinearMap_iff_notMem_supp_cokernel` applies this to f : A ⟶ B: its stalk map at x is surjective exactly when x is outside the support of `cokernel f`. Stalks preserve cokernels, and a linear map is surjective exactly when its cokernel is zero. If B has finite type, `isFiniteType_cokernel` gives finite type of the quotient and `isClosed_supp_cokernel` gives closedness of its support, so the surjectivity locus is open. `stalkLinearMap_comp` and `stalkLinearMap_id` give functoriality of the stalk map, and `surjective_stalkLinearMap_of_section` uses them to prove stalk surjectivity for a split epimorphism.

The containment of the support of a cokernel in the support of the target, its invariance under composition with isomorphisms and epimorphisms, and the surjectivity criterion for a composite, which the module docstring announces, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/StalkSupport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 9 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.supp_cokernel_comp_isIso`, `AlgebraicGeometry.Scheme.Modules.supp_cokernel_epi_comp`, `AlgebraicGeometry.Scheme.Modules.supp_cokernel_subset_supp`, `AlgebraicGeometry.Scheme.Modules.surjective_stalkLinearMap_of_comp`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.Modules.stalkFunctor` is `AlgebraicGeometry.Scheme.Modules.stacksStalkFunctor` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
