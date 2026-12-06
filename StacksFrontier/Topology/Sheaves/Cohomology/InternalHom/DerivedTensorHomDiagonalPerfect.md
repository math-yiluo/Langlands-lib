# The morphism K ⊗^L RSheafHom(M, L) → RSheafHom(M, K ⊗^L L) at a perfect M

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedTensorHomDiagonalPerfect`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed site with structure sheaf 𝒪 (`RingedSite.{u, u, u}`). The variable block asks for sheafification of abelian sheaves with `WEqualsLocallyBijective` on X and on every slice X/V, for the sheaf compositions along the forgetful functors on the slices, and for an additive tensor product of 𝒪-modules with total tensor complexes.

## Main results

- `isIso_derivedTensorHomDiagonal_of_isPerfect` (Tag 0ATN, part (1)): for objects K, L, M of D(𝒪) with M perfect (`X.IsPerfect M`, Tag 08G5), the morphism `derivedTensorHomDiagonal X K L M` : K ⊗^L RSheafHom(M, L) → RSheafHom(M, K ⊗^L L) of Tag 0BYS is an isomorphism. Nothing is assumed of K or L.
- `quasiIso_restrictComplexMap_derivedTensorHomMapOfModels_of_isStrictlyPerfect`: for complexes A, I, N, J with I and J K-injective, A|_U K-flat, a quasi-isomorphism q : Tot(A ⊗ I) → J and a quasi-isomorphism to N|_U from a strictly perfect complex over X/U, the restriction to U of the complex-level map `derivedTensorHomMapOfModels X q` is a quasi-isomorphism.
- `restrictComplexMap_derivedTensorHomMapOfModels_comp_complexMap`: for I and J K-injective, the restriction to U of that map, followed by the comparison SheafHom(N, J)|_U → SheafHom(N|_U, J|_U), equals the same map formed over X/U at the restricted models, up to the isomorphisms `tensorTotalOverIso` and the comparison for SheafHom(N, I).

`homMap_id_factor_iso` (SheafHom(N, g) = SheafHom(N, e) ≫ SheafHom(N, e⁻¹ ≫ g) for an isomorphism e) and `isIso_tensorTotalMap_id_iso` (id ⊗ e is an isomorphism) are auxiliary.

The main theorem chooses a K-flat representative of K whose restriction to every member of every covering is K-flat, the chosen K-injective representative of L, and a covering on whose members M has strictly perfect models. By `isIso_derivedTensorHomDiagonal_of_coversTop` it is enough that the complex-level map restrict to a quasi-isomorphism on each member, which is the second result. That one combines the globally strictly perfect case `isIso_derivedTensorHomDiagonal_of_isFiniteFreeSummand` over X/U, the criterion through arbitrary models, the third result, and the K-injectivity of restrictions of K-injective complexes (Tag 08FI).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0ATN](https://stacks.math.columbia.edu/tag/0ATN) | `isIso_derivedTensorHomDiagonal_of_isPerfect` | part (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonalPerfect.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
