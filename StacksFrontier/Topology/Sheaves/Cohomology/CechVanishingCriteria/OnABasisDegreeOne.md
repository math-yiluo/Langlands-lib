# Degree-one sheaf cohomology from Čech vanishing

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechVanishingCriteria.OnABasisDegreeOne`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Degree-one Čech vanishing for a cycle object of an injective resolution, on a cofinal collection of covers, implies vanishing of the corresponding derived group of sections.

## Covers and coefficients

In `Stacks.Cohomology.Basis`, `OpenCover` packages a family, indexed by a type in the universe of X, whose union is the specified open. `OpenCover.Refines` requires the same union and each finer member inside a coarser one. `compactOpens` is the set of quasi-compact opens. `CechCohomologyIsZero` expresses Čech vanishing for a sheaf of modules via zero homology. The coefficients are an abelian category 𝒜 with a functor T to abelian sheaves on X; `abPresheaf T A` is the presheaf of T(A), `sec` the map on sections induced by a morphism of coefficients, `secFunctor` takes sections over an open W, `Hobj` gives its right-derived groups and `secComplex` the complex of sections of an injective resolution.

`res`, `ofElt` and `cechMk` handle restrictions and Čech cochains elementwise; `eq_of_res_eq` and `exists_res_eq_of_compatible` are separatedness and gluing for abelian sheaves, through `coverSieve`, for covers indexed in any universe.

## Comparison and vanishing

`exists_map_eq_of_isLimit_kernelFork`: a functor to abelian groups preserving zero morphisms and finite limits makes a kernel fork exact on elements. `exists_sec_eq_of_cech_isZero` takes a kernel G of a coefficient map d from A to A′. If a section of A′ has local lifts along d on a cover, and degree-one Čech cohomology of the image of G under T vanishes on that cover, the section lifts over the whole open. The differences of the local lifts form a Čech 1-cocycle in G, and a 0-cochain bounding it corrects the lifts so that they glue.

`isZero_Hobj_succ_of_cech_isZero` gives Hᵐ⁺¹(U, F) = 0 for U in a set B of opens, given an injective resolution I• of F, the m-th cycle object G of I• as a kernel of Iᵐ → Iᵐ⁺¹, a collection of covers refining, with the same union, every cover of each member of B, and degree-one Čech vanishing for G on each cover of the collection. Exactness of T on the resolution (`map_cocomplex_exactAt`) supplies local lifts of a cocycle (`exists_cover_res_eq_d`, the section-level form of Tag 01E3); they are moved to such a refinement and glued by the comparison. For m = 0 the cycle object is F, and this is the first-degree case of Tag 01EW.

The comparison needs T additive and left exact; the vanishing theorem also needs T right exact, enough injectives in 𝒜, and `HasSheafify` and `WEqualsLocallyBijective` for abelian sheaves.

## Watch for

The module docstring announces a separate degree-one theorem, its restatement with the hypotheses of Tag 01EW and an all-degree theorem with Čech vanishing of the cycle objects as a hypothesis; the file holds none of them.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Arcata 1.1 | `coverSieve` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechVanishingCriteria/OnABasisDegreeOne.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 65 declarations of the source file 62 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.Basis.isZero_Hobj_of_cechCycles_isZero`, `Stacks.Cohomology.Basis.isZero_Hobj_one_of_cech_isZero`, `Stacks.Cohomology.Basis.isZero_Hobj_one_of_cech_isZero_on_basis`.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
