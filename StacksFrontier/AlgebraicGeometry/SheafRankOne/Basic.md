# An invertible module sheaf is locally free of rank one

Module `StacksFrontier.AlgebraicGeometry.SheafRankOne.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed space whose stalks are local rings, a sheaf of modules invertible for the sheafified tensor product (`AlgebraicGeometry.SheafOfModules.IsInvertible`) is finite locally free of rank one: `isFiniteLocallyFreeOfRank_one_of_isInvertible`. This is the second clause of Tag 0B8M; the converse and the counterexample without local stalks are not proved here. `isFiniteLocallyFreeOfRank_one_of_isInvertible_scheme` is the case of a scheme, with the structure sheaf `X.ringCatSheaf` and no hypothesis on the stalks.

Invertibility supplies a partner presheaf of modules `N` and a morphism `η : L ⊗ N ⟶ 𝒪` which is a local isomorphism before sheafification (`exists_localIso_of_isInvertible`, on a site with weak sheafification and `WEqualsLocallyBijective`). `contract η U n` is the contraction `l ↦ η(l ⊗ n)`; `bijective_contract`: if `η(m ⊗ n)` is a unit, `η` is locally injective and `L` is separated (`isSeparated_val`), contraction against `n` is bijective over every restriction. Injectivity (`eq_zero_of_contract_eq_zero`) applies `pairLeft` to a locally vanishing pure tensor. `trivialization` packages these bijections, and `isFiniteLocallyFreeOfRank_one_of_trivialization` turns trivializations on a family covering the terminal object into finite local freeness of rank one, assuming the sheafification hypotheses on all slices.

On a ringed space, `exists_isUnit_contract` finds such `m` and `n` near a point with local stalk: lift `1` locally as a sum of pure tensors; one of the contractions has a unit germ, hence is a unit on a smaller open. `exists_cover_trivialization_of_isInvertible` applies this at every point.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 2 XIV 1.8.2.1 | `isSeparated_val` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SheafRankOne/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 19 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafRankOne.contract_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
