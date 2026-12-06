# Eventually invertible transitions and monic homology projections

Module `StacksFrontier.Homology.DerivedCategory.InverseSystem.MonoHomologyProjection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isIso_map_to_of_successive_isIso`: when every successive transition of a tower ℕᵒᵖ ⥤ D from index N onward is invertible, so is the transition from each n ≥ N down to N. `isZero_firstDerivedLimit_of_eventually_iso`: for such a tower of abelian groups, the first derived limit `Rlim.firstDerivedLimit F`, defined as the cokernel of the difference map on the product, is zero; `isZero_cokernel_difference_of_eventually_iso` states this for the explicit cokernel. The proof makes the tower an essentially constant pro-object, hence Mittag-Leffler, and applies `Rlim.isMittagLeffler_iff_isZero_rightDerivedLim_one_and_countable_coproduct` together with the cokernel description of the first derived limit.

`mono_homology_eval_of_epi` applies an additive exact functor E to the long exact cohomology sequence of a distinguished triangle in D(A): if E sends the second arrow on Hᵐ⁻¹ to an epimorphism, E kills the connecting map and sends the first arrow on Hᵐ to a monomorphism.

The module docstring announces the monomorphism of the projection from a derived limit onto an eventual term, which is not in the file, and lists `Stacks.Cohomology.mono_projection_of_difference`, which is in the imported module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.OlssonLaszloSituation`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/InverseSystem/MonoHomologyProjection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `isIso_homology_eval_of_isZero`, `mono_homology_projection_of_eventually_iso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
