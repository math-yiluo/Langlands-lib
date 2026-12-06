# Local freeness, free stalks and fibre rank

Module `StacksFrontier.AlgebraicGeometry.FiberRank.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file compares the conditions of Tag 05P2 on a module F on a scheme X: flatness with finite presentation, free stalks, local freeness and finite local freeness, through the stalks. The fibre rank `fiberRank F x`, the dimension of the residue-field fibre of F at x, is imported.

## Local freeness

Mathlib's `SheafOfModules.IsLocallyFree`, the existence of local generators data forming a local free basis, agrees with the pointwise condition `Scheme.Modules.IsLocallyFree` that every point has a neighbourhood on which F is free (`isLocallyFree_iff_pointwise`). On a member of a locally free covering, F restricts to the free module on that member's generators (`nonempty_restrict_iso_free_of_isLocallyFreeData`), and pointwise trivializations whose index types all have r elements assemble into a local free basis of rank r (`exists_isFiniteLocallyFreeOfRankData_of_pointwise`). A pointwise locally free module of finite type is finite locally free (`isFiniteLocallyFree_of_isLocallyFree_of_isFiniteType`), because the trivializing index sets index bases of finite stalks.

## Flatness, stalks and fibre rank

- `isFlat_of_isLocallyFree` and `isFlat_of_isFiniteLocallyFree`: a (finite) locally free module is flat, checked on stalks, which are free.
- `isFiniteType_of_isFinitePresentation`: a module of finite presentation is of finite type.
- `free_stalk_of_isFlat`: a flat module of finite presentation has free stalks, each being a finite flat module over a local ring.
- `pointwise_isLocallyFree_of_free_stalks`: a module of finite presentation with free stalks is pointwise locally free; a finite basis of the stalk spreads to a neighbourhood by the imported `Stacks.SheafOfModules.exists_iso_free_over_of_stalk_iso_free`.
- `isLocallyConstant_fiberRank` and `isFiniteType_and_free_stalks_and_isLocallyConstant_fiberRank`: a finite locally free module has locally constant fibre rank, is of finite type and has free stalks.
- `fiberRank_eq_rank_of_isFiniteLocallyFreeOfRank`: the fibre rank of a finite locally free module of constant rank r is r everywhere; `fiberRank_eq_zero_of_subsingleton_stalk`: it is zero where the stalk vanishes; `fiberRank_eq_finrank_stalk` is an alias of the imported computation of the fibre rank as the rank of a free stalk.

## Germs

`finite_germ_lifts` lifts finitely many stalk elements to sections on one neighbourhood inside a prescribed open, and `germ_map_section` says germs are compatible with restriction. `exists_combination_of_germ_mem_span` turns a germ lying in the span of finitely many germs into a linear combination of sections on a smaller neighbourhood. The germs of local generators span every stalk of their domain (`span_germs_of_local_generators`), and for F of finite type a finite family spanning the stalk at one point spans the stalks on a neighbourhood (`span_germs_near`).

The definition of `fiberRank`, the equivalence of the four conditions and the fibre-rank computation on a trivializing chart announced in the module docstring are not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.4.1 | `isFlat_of_isLocallyFree` | special case |
| EGA | IV 2.1.12 | `isFlat_of_isLocallyFree` | (b) ⇒ (a) with U = X |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiberRank/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 23 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.fiberRank_eq_card_of_trivialization`, `AlgebraicGeometry.Scheme.Modules.finrank_baseChange_eq_card`, `AlgebraicGeometry.Scheme.Modules.flat_finitePresentation_locallyFree_tfae`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 3 others belong to declarations left out.
