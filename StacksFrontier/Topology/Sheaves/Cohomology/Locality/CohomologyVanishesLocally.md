# Cohomology of module sheaves over an open, and finite colimits under forgetting

Module `StacksFrontier.Topology.Sheaves.Cohomology.Locality.CohomologyVanishesLocally`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a `RingCat`-valued sheaf on the open-cover site of a topological space X. The file's standing hypotheses are that abelian-group sheafification exists on this site, that the sheafification equivalences are the locally bijective morphisms, and that `SheafOfModules R` has enough injectives.

## Main definitions and results

- `secF R U` is the sections functor Γ(U, −) from sheaves of R-modules to abelian groups: the forgetful functor `SheafOfModules.toSheaf R` followed by sections over U. The instance `secAdditive` says that sections over U of sheaves of abelian groups form an additive functor, and `secFAdditive` that `secF R U` is additive.
- `Hfunctor R U n` is its n-th right derived functor Hⁿ(U, −), Mathlib's `Functor.rightDerived`, computed through injective resolutions; `Hgroup R U n F` is its value Hⁿ(U, F) on a sheaf F.
- `exists_opens_cover_of_mem_grothendieckTopology`: a covering sieve S on an open U gives a family of opens, indexed by a type in the universe of X, each contained in U with its inclusion in S, whose supremum is U. It uses none of the standing hypotheses.
- `preservesColim_comp_transfer`: if G preserves the colimit of a diagram E that has a colimit, and G ⋙ F preserves it too, then F preserves the colimit of E ⋙ G.
- `toSheafPFC`: the forgetful functor `SheafOfModules.toSheaf R`, from sheaves of R-modules to sheaves of abelian groups, preserves finite colimits.

For `toSheafPFC`, both categories compute colimits by sheafifying presheaf colimits. Sheafification of presheaves of modules is a left adjoint whose counit is an isomorphism, and followed by the forgetful functor it is isomorphic to forgetting to presheaves of abelian groups and then sheafifying, a composite of two functors that preserve finite colimits; the transfer lemma concludes.

## Watch for

R is a sheaf of not necessarily commutative rings in the Lean statements. The module docstring also announces restriction maps on Hⁿ and the vanishing of a positive-degree class on the members of an open covering (Tag 01E3); neither is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 12.1.1 | `secF` | partial |
| SGA | 4½ Arcata 1.6.5 | `secF` | special case |
| EGA | 0 12.1.1 | `Hfunctor` |  |
| SGA | 4 V 2.4.1 | `Hfunctor` | special case |
| SGA | 4½ Cycle 1.1.3 | `Hfunctor` | special case |
| EGA | 0 12.1.1 | `Hgroup` |  |
| SGA | 3 III 4.5 | `Hgroup` | R¹Γ(Y₀, −) |
| SGA | 4 V 2.4.1 | `Hgroup` | special case |
| SGA | 4½ Cycle 1.1.3 | `Hgroup` | special case |
| SGA | 4½ Arcata 1.1 | `exists_opens_cover_of_mem_grothendieckTopology` | necessary direction |
| SGA | 4½ Arcata 1.6.4 | `exists_opens_cover_of_mem_grothendieckTopology` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/Locality/CohomologyVanishesLocally.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 8 are kept. The 10 left out are not needed by the results for which the extract is made: `Hrestrict`, `HrestrictNT`, `exists_cover_homologyMap_eq_zero`, `locality_of_cohomology`, `mapCyclesIsoClean`, `mapCyclesIsoClean_hom_iCycles`, `presheafToSheafPFC`, `secCx`, `secRestrict`, `toSheaf_cocomplex_exactAt`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 11 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
