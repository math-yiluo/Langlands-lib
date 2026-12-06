# A morphism of ringed sites for coarsening the topology

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ChangeOfTopology.CoarseningMorphismOfRingedSites`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed site S and a coarser topology J′ ≤ J, the identity functor of C is a morphism of sites from J′ to J (`isMorphismOfSites_id_of_le`), and with the identity structure map it gives the morphism of ringed sites `coarseningHom` from S to its coarsening. On module sheaves, pushforward regards a J-sheaf as a J′-sheaf (`pushforwardToposCoarseningHomIso`, an identity) and pullback is J-sheafification (`pullbackToposCoarseningHomIso`, by uniqueness of left adjoints). Pullback preserves finite limits and colimits, so its left-derived functor on the homotopy category exists (`hasLeftDerivedFunctor_pullbackOnHomotopy_coarseningHom`).

`isZero_homology_derivedPushforwardCoarsening_obj`: if every object has a J′-covering by members of a family B and a J-module sheaf M has vanishing degree-p cohomology on every member of B, then the degree-p cohomology of the derived pushforward of M placed in degree zero vanishes. The result does not require p to be positive.

The module docstring also mentions two `rfl` lemmas on the values of the pushforward that are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ChangeOfTopology/CoarseningMorphismOfRingedSites.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 9 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.pushforwardTopos_coarseningHom_map_val`, `AlgebraicGeometry.RingedSite.pushforwardTopos_coarseningHom_obj_val`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
