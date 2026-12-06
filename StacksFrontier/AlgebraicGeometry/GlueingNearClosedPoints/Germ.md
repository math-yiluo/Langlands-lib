# Gluing schemes of finite presentation at a closed point

Module `StacksFrontier.AlgebraicGeometry.GlueingNearClosedPoints.Germ`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let S be a scheme, s a closed point of S and U = S ∖ {s} (`puncturedOpen hs`), whose inclusion is assumed quasi-compact. Put T = Spec 𝒪_{S,s} and let V be the preimage of U in T (`puncturedLocalScheme`).

## Main definitions and results

- `glueingDataNearPoint S U s`: the iso-comma category of the base-change functors `restrictOpenToPuncturedLocal` and `restrictLocalToPuncturedLocal` into schemes of finite presentation over V. An object is a scheme of finite presentation over U, one over T, and an isomorphism of their restrictions to V; a morphism is a pair of maps over the two bases compatible with these isomorphisms. `openComponent` and `localComponent` are its two projections.
- `restrictionFunctorAtPoint`: sends a scheme of finite presentation over S to its base changes to U and to T, together with `restrictionComparisonAtPoint`, the associativity isomorphism of base change for the square formed by U → S and T → S. `canonicalOverlapIso` is the same comparison for any scheme over S.
- `restrictionFunctorAtPoint_isEquivalence` (Tag 0BPA): for s closed with U → S quasi-compact, `restrictionFunctorAtPoint` is an equivalence of categories.
- `notMem_puncturedOpen`, `isRetrocompact_of_quasiCompact_ι` and `eq_top_of_puncturedOpen_le`: s ∉ U; an open with quasi-compact inclusion is retrocompact; an open containing U and s is all of S.

## Proof

The proof works with `FinitePresentationNeighborhoodModel S U s`, schemes of finite presentation over an open neighbourhood of U ∪ {s} (`OpenNeighborhood`), and with `restrictionMorphisms`, the morphisms of such models forming a cartesian square over an inclusion of neighbourhoods. T is the cofiltered limit of the affine open neighbourhoods W of s, and retrocompactness of U makes V the limit of the quasi-compact quasi-separated schemes W ∩ U, with affine transition maps. Descent of finite presentation gives, for W small enough, a model of the local component and of the overlap isomorphism; glueing with the open component over U ∪ W gives essential surjectivity of the comparison functor from models to glueing data. Likewise a morphism of glueing data descends to a smaller W and glues there, giving a right fraction, and two morphisms with equal images agree after shrinking the neighbourhood.

Since U ∪ {s} = S, every neighbourhood model lives over S and every restriction morphism is an isomorphism, so the comparison functor is an equivalence without localizing. Forgetting the neighbourhood (`neighborhoodModelToAmbient`) is then an equivalence onto schemes of finite presentation over S, and the comparison functor is isomorphic to forgetting followed by `restrictionFunctorAtPoint`: the overlap isomorphism is part of the datum, and the comparison identifies it with `canonicalOverlapIso`.

The equivalence for an arbitrary retrocompact open U and a point outside it, announced in the module docstring, is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BPA](https://stacks.math.columbia.edu/tag/0BPA) | `restrictionFunctorAtPoint_isEquivalence` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GlueingNearClosedPoints/Germ.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 212 declarations of the source file 183 are kept. The 29 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
