# Isomorphisms on twists for degree-one generated sources

Module `StacksFrontier.AlgebraicGeometry.ProjTwistMono.Assembly`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let ψ be a homomorphism between ℕ-graded commutative rings A and B in a common universe. If ψ is surjective in all sufficiently large degrees and A is generated in degree one over A₀, the canonical comparison between the pullbacks of the n-th twisting sheaves is an isomorphism on the domain of the induced Proj map.

The theorem `isIso_projMapData_twistMap` gives this for every integer n, with eventual degreewise surjectivity `hψ` and degree-one generation `hgen`. The definition `pullbackTwistIsoUnit` applies to any ℕ-graded commutative ring C and any homogeneous p and q with degrees e + 1 and e. It identifies the pullback of 𝒪(n) along D₊(pq) ↪ Proj(C) with the structure sheaf there, using the trivializing section (p/q)ⁿ.

Degree-one generation supplies charts of this form around the image and the ambient point of each point of the domain. On the intersection of their inverse images, both pulled-back twists become trivial. Eventual surjectivity supplies epimorphy of the comparison, and an epimorphism between the two locally trivial rank-one modules is an isomorphism.

The theorem is part (3) of Stacks Project Tag 01N1. The trivializations used in its proof are on the individual opens of the cover. Further references are Tag 01N0, Tag 01MY, and Tag 01MU.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01N1](https://stacks.math.columbia.edu/tag/01N1) | `isIso_projMapData_twistMap` | part (3): isomorphisms on all twists |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTwistMono/Assembly.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
