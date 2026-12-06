# The Mayer–Vietoris short exact sequence of an injective sheaf of modules

Module `StacksFrontier.Topology.Sheaves.Cohomology.MayerVietoris.RestrictionCoverShortExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space, O a sheaf of rings on X (all in one universe u), and U, V opens with U ⊔ V = ⊤. With j the inclusion of an open, the file proves that for an injective sheaf of O-modules I the sequence 0 → I → j_{U*}(I|_U) ⊕ j_{V*}(I|_V) → j_{U∩V*}(I|_{U∩V}) → 0 is short exact.

## Main definitions and results

- `restrictPush O U` is the endofunctor `jStar U O ⋙ jPush U O` of sheaves of O-modules, restriction to U followed by pushforward; its sections over W are those of the argument over W ⊓ U, and `restrictPush_additive` makes it additive. `restrictPushOpenIntersectionIso` identifies it with the pushforward along `openIntersection U`, the functor W ↦ W ⊓ U, with ring map `openIntersectionRingMap`.
- For T ≤ U, `restrictPushTransition O T U hTU` is a natural map from `restrictPush O U` to `restrictPush O T`, the restriction from W ⊓ U to W ⊓ T on sections (`restrictPushTransition_app_val_app`). The unit of `jStarAdjunction U O` is the restriction from W to W ⊓ U (`jStarAdjunction_unit_app_val_app`), and followed by the transition map it is the unit for T (`restrictPushTransition_unit`).
- `restrictionCoverMiddle` is the pointwise biproduct of `restrictPush O U` and `restrictPush O V`; `restrictionCoverFirst` is the pair of units, `restrictionCoverSecond` the difference of the two transition maps to `restrictPush O (U ⊓ V)`, and `restrictionCoverFirst_comp_second` says they compose to zero.
- `restrictionCoverShortComplex O U V K` applies the three functors degreewise to a ℤ-indexed cochain complex K. If every Kⁿ is injective, `restrictionCoverDegreeShortExact` gives short exactness on sections over every open W in each degree, and `restrictionCoverShortExact` short exactness as a short complex of cochain complexes.
- `restrictionCoverShortExact_object`: for an injective M the short complex M → `restrictionCoverMiddle O U V` M → `restrictPush O (U ⊓ V)` M is short exact, the case of K concentrated in degree 0.

On sections over W, injectivity of the first map and exactness in the middle are the locality and gluing halves of the sheaf condition for the cover of W by W ⊓ U and W ⊓ V (`sheafSections_ext_cover`, `sheafSections_glue_cover` for a sheaf of types, `openIntersection_cover`). Surjectivity of the second map is the surjectivity of the restriction maps of an injective sheaf of modules, `injective_restriction_surjective` of an imported file (Tag 01EA). Short exactness passes to sheaves of modules because the evaluation functors on presheaves of abelian groups jointly reflect short exactness.

## Watch for

The second map sends (s, t) to s|_{U∩V} − t|_{U∩V}. The module docstring cites Tags 01EB and 01EC, whose proofs use this sequence, and Tag 08BV, whose derived-category statement is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/MayerVietoris/RestrictionCoverShortExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
