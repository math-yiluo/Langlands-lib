# Composing base changes and tracking the projections

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometric.BaseChangeTower`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X → S, g : E → S, h : K → E and g′ : K → S with `g' = h ≫ g`, `AlgebraicGeometry.baseChangeTowerIsoTo` is the isomorphism from the iterated base change (X ×_S E) ×_E K to X ×_S K, obtained from Mathlib's `pullbackLeftPullbackSndIso` by transport along the given equality. `baseChangeTowerIsoTo_hom_fst` and `baseChangeTowerIsoTo_hom_snd` compute its composites with the projections to X and to K. `image_mem_irreducibleComponents_of_iso`: an isomorphism of schemes carries an irreducible component to an irreducible component, by the induced homeomorphism.

The module docstring also announces a characterization of morphisms compatible with the projections, the transport of irreducible components by preimage, and the transport of invariant subsets; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometric/BaseChangeTower.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 4 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.baseChangeTowerIsoTo_comp_of_projection`, `AlgebraicGeometry.comp_base_apply_eq`, `AlgebraicGeometry.image_eq_of_image_eq_of_comm`, `AlgebraicGeometry.preimage_eq_image_inv_of_iso`, `AlgebraicGeometry.preimage_eq_of_comp_eq`, `AlgebraicGeometry.preimage_mem_irreducibleComponents_of_iso`, `AlgebraicGeometry.surjective_hom_base_of_iso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
