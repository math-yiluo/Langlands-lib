# Stalks after restriction to an open

Module `StacksFrontier.Topology.Sheaves.Stalk.Restrict`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The restriction of a presheaf P to an open inclusion j sends an open W of the subspace to the sections of P over j(W). Its stalk at u is canonically the stalk of P at j(u).

`imF` is the image functor on opens. `stalkRestrictIso` uses Mathlib's stalk isomorphism for the restriction of a presheafed space along an open embedding. `stalkRestrictIso_germ` says that it identifies a germ from W with the germ of the same section from j(W). This formula proves `stalkRestrictIso_naturality` by checking on germ maps.

`isIso_stalkFunctor_map_whiskerLeft_iff` uses naturality to transfer invertibility of a presheaf morphism on the original stalk to and from the restricted stalk. The value category has colimits, and its morphism universe is the universe of the space.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Stalk/Restrict.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
