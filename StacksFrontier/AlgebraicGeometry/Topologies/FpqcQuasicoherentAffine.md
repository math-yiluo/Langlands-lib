# The map on affine sections as scalar extension

Module `StacksFrontier.AlgebraicGeometry.Topologies.FpqcQuasicoherentAffine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring map φ : R → T, `specSectionsMap` gives the R-linear map from global sections of F on Spec R to sections of its pullback on Spec T, with restricted scalars. It is induced by the pullback–pushforward unit and is natural in F.

For F associated to an R-module M, `tildeSectionsPullbackIso_specSectionsMap` identifies this map with m ↦ 1 ⊗ m under the comparison with T ⊗_R M. The comparison identifies the two adjunction units. For quasi-coherent F, `sectionsPullbackIso_specSectionsMap` gives the same formula by the affine equivalence and naturality. No flatness is assumed. The module docstring also announces the canonical map for an arbitrary morphism of schemes and its compatibility with composition, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Topologies/FpqcQuasicoherentAffine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 6 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.Sites.pullbackSectionsMap_sectionsPullbackMap`, `Stacks.Sites.sectionsPullbackMap`, `Stacks.Sites.specOver`, `Stacks.Sites.specOverMap`, `Stacks.Sites.specOverMap_left`, `Stacks.Sites.specSectionsMap_apply`, `Stacks.Sites.spec_map_comp_eq`, `Stacks.Sites.topUnitMap_pullbackCongr`, `Stacks.Sites.topUnitMap_topUnitMap`, `Stacks.Sites.unit_app_pullbackComp_inv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
