# A small index for descent along dominant limits

Module `StacksFrontier.AlgebraicGeometry.Limits.SmallDominantIndex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a directed inverse system of schemes affine over S, suppose its limit is affine over S and the projections are quasi-compact and scheme-theoretically dominant. The theorem `exists_small_isLimit_whisker_of_isSchemeTheoreticallyDominant` finds a directed preorder in the scheme universe whose monotone map into the original index makes the reindexed cone limiting for this diagram; no initiality of that map is asserted. On a common affine cover of S, the opposite section diagrams have colimits with injective structure maps. Choose a small directed index carrying representatives of all colimit elements on those charts; injectivity gives the colimit relations, and the affine-cover pullbacks jointly reflect the limit. These steps are separate results: `isLimit_of_isLimit_overPullback` tests a cone over a cofiltered diagram over S, which has a limit, by base change to an open cover; `isLimit_of_isLimit_globalSections` tests a cone of affine schemes on global sections; `exists_small_directed_factor` factors a family of indices, indexed in the scheme universe, through a small directed preorder; and `exists_eq_ι_app_of_isColimit` lifts each element of a filtered colimit of rings to a stage.

For quasi-compact quasi-separated stages, affine transitions, and dominant limit projections, `Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation_of_dominant` descends a map over the base to a target locally of finite presentation. The corresponding equality theorem `Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType_of_dominant` needs only quasi-compact stages and a locally finite type target: two maps over the base from the same stage that agree on the limit agree at a later stage. Both run the reduction to a `u`-small subsystem on the tail of stages above a given one and apply the corresponding results for a `u`-small index to that subsystem. The slice variants `Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation_of_dominant_slice` and `Scheme.exists_hom_hom_comp_eq_comp_of_locallyOfFiniteType_of_dominant_slice`, for a system indexed by the slice of `Iᵒᵖ` over `op i₀`, restrict along `tailToOver`, which is initial (`initial_tailToOver`; for the equality variant composed with `Over.map`, initial by the instance `CategoryTheory.Over.initial_map`); there the equality variant allows the two maps to start at different stages.

The module docstring lists `Scheme.exists_hom_hom_comp_eq_comp_of_locallyOfFiniteType_of_dominant` among its results; the file has no declaration of that name, and the non-slice equality result is `Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType_of_dominant`.

Stacks Project, Tags 01ZC and 01YT; the slice results fit the systems of Tag 0CNQ.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/SmallDominantIndex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
