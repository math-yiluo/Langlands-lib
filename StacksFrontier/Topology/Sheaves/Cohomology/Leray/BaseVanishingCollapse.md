# Cohomology as global sections of the higher direct images

Module `StacksFrontier.Topology.Sheaves.Cohomology.Leray.BaseVanishingCollapse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a morphism of ringed spaces (in `RingedSpace.{u, u}`) and F a sheaf of 𝒪_X-modules. Hⁱ(X, -) is the i-th right derived functor of the abelian-group-valued global sections Γ(X, -), and R^q f_* that of the module pushforward `modulePushforward f`, both Mathlib's ℕ-indexed right derived functors.

The file defines, with no hypothesis on F, the canonical map `cohomologyToSectionsHigherDirectImage f F q : H^q(X, F) ⟶ Γ(Y, R^q f_* F)`. For the chosen injective resolution I of F, let K = f_*(I^•) (`pushforwardInjectiveResolution f F`). Since Γ(X, -) is f_* followed by Γ(Y, -), H^q(X, F) is the q-th homology of Γ(Y, K) and R^q f_* F is H^q(K); the map is the comparison H^q(Γ(Y, K)) ⟶ Γ(Y, H^q(K)) read through these two identifications. The docstring calls it the edge morphism of the Leray spectral sequence, but no spectral sequence is used.

## Main results

- `isIso_cohomologyToSectionsHigherDirectImage_of_vanishing` (part (2) of Tag 01F4): if H^p(Y, R^q f_* F) = 0 for all p > 0 and all q, the map above is an isomorphism for every q.
- `nonempty_cohomology_iso_higherDirectImage_of_vanishing`: under the same hypothesis, there exists an isomorphism H^q(X, F) ≅ H^0(Y, R^q f_* F); it is the first result composed with Γ(Y, -) ≅ H^0(Y, -), and only its existence is stated.

The proof: the terms of K are Γ(Y, -)-acyclic by Tag 01EX part (2), the hypothesis says that the cohomology objects of K are Γ(Y, -)-acyclic, and under these two conditions the comparison is an isomorphism by `Stacks.Cohomology.RightDerivedCoEdge.isIso_homologyToMapHomology_of_acyclic`. A private lemma translates the library's acyclicity `stacksRightAcyclic` into the vanishing of Mathlib's derived functors in positive degrees.

## Watch for

The vanishing is assumed for every q even for a single q in the conclusion, since all cohomology objects of K must be acyclic. Part (1) of Tag 01F4 is not proved here. The docstring also cites Tags 015C and 015D.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01F4](https://stacks.math.columbia.edu/tag/01F4) | `isIso_cohomologyToSectionsHigherDirectImage_of_vanishing` | part (2) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/Leray/BaseVanishingCollapse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
