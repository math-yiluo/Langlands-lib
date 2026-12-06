# Local generators and finite local freeness

Module `StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.LocallyFreeSite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A covering family with free trivializations gives local generators: in each member take the sections of the corresponding free basis. If the bases are finite, these data exhibit finite local freeness. On a scheme, the equivalence between sheaves on the slice site over an open and sheaves on the open subscheme respects free sheaves, so it converts trivializations in either direction.

As a result, existence of finite free trivializations on neighborhoods of every scheme point is equivalent to finite locally free data expressed by local generators on the open site. The module docstring also announces comparisons for local freeness without finiteness and of fixed rank, and an affine criterion for associated sheaves of modules; these are not in the file.

## Trivializations

On a site whose slices admit weak sheafification of abelian presheaves with locally bijective maps as the sheafification equivalences, `localGeneratorsDataOfFreeIsoFamily` builds local generators from a covering family of free trivializations. The basis can vary with the covering member. When these bases are finite, `isFiniteLocallyFree_of_free_iso_family` supplies finite locally free data.

For an open U of a scheme, `freeOverEquivIso` compares free sheaves on the slice and on the open subscheme. The constructions `restrictIsoFree` and `freeIsoOver` transport trivializations in the two directions. The equivalence `isFiniteLocallyFree_iff_localGenerators` identifies the scheme predicate with its site version: one direction chooses a neighborhood at every point and the other uses a covering member containing the point.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/LocallyFreeSite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 8 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.scheme_rank_transport_iso`, `Stacks.Modules.isFiniteLocallyFreeOfRank_iff_localGenerators`, `Stacks.Modules.isLocallyFree_iff_localGenerators`, `Stacks.Modules.isLocallyFree_of_free_iso_family`, `Stacks.Modules.tilde_isFiniteLocallyFreeOfRank_iff_module`, `Stacks.Modules.tilde_isFiniteLocallyFree_iff_module`, `Stacks.Modules.tilde_isLocallyFree_iff_module`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
