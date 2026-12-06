# The map M ⊗^L K^∨ → RSheafHom(K, M) at a perfect object of a ringed site

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedCompositionPerfect`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed site with structure sheaf 𝒪 (`RingedSite.{u, u, u}`), D(𝒪) the derived category of 𝒪-modules, and T a derived tensor product. The variable block asks for sheafification of abelian sheaves with `WEqualsLocallyBijective` on X and on every slice X/V, for `HasSheafCompose` on the slices along forgetful functors of rings, and for an additive tensor product of 𝒪-modules whose total tensor complexes exist.

## Main results

- `isIso_derivedTensorDualToSheafHom_of_isPerfect`: for a perfect L (`X.IsPerfect L`, Tag 08G5) and any M in D(𝒪), the canonical map M ⊗^L L^∨ → RSheafHom(L, M) of Tag 08JD is an isomorphism (the third assertion of Tag 08DQ).
- `isIso_derivedSheafHomComposition_structureSheaf_of_isPerfect`: for any derived internal Hom, a perfect K and any M, the composition morphism RSheafHom(𝒪, M) ⊗^L RSheafHom(K, 𝒪) → RSheafHom(K, M) of Tag 0A98 is an isomorphism. The first result is this one preceded by M ≅ RSheafHom(𝒪, M).
- `isIso_derivedSheafHomComposition_of_isFiniteFreeSummand`: the global strictly perfect case. If P has finitely many nonzero terms, each a direct summand of a finite free module, I and J are K-injective and 𝒪[0] → J is a quasi-isomorphism, the composition morphism at (P, J, I) is an isomorphism.
- `quasiIso_restrictComplexMap_compositionMapOfModels_of_isStrictlyPerfect`: the local step. With J, I and the augmentation as above, a quasi-isomorphism f : H → SheafHom(E, J) with H|_U K-flat, and a quasi-isomorphism to E|_U from a strictly perfect complex over X/U, the restriction to U of `compositionMapOfModels X E J I f` is a quasi-isomorphism.
- `isIso_Q_map_tensorTotalMap_left_of_isKFlat_right`: if c : A → A₀ is a quasi-isomorphism and Z is K-flat, then c ⊗ id_Z on total tensor complexes is one; nothing is asked of A or A₀. It comes from the naturality `comparisonRight_tensorTotal_naturality_left` of the right K-flat comparison of Tag 06YU.

`restrictComplexStructureSheafIsoAt` identifies (𝒪[0])|_U with 𝒪_U[0]; `tensorTotalMap_comp_compositionMap_eq` and `compositionMapOfModels_restrict_square` give the bifunctoriality and the restriction square of the complex-level model.

Invertibility of derived composition is equivalent to quasi-isomorphy of the complex-level model, which is local on the site; perfectness gives a covering on whose members K has strictly perfect models. In the strictly perfect case the right tensor factor is modelled by the dual SheafHom(P, 𝒪[0]), K-flat by the ringed-site form of Tag 0GM5; dinaturality in the middle object moves the augmentation into the left factor, and the composition morphism with middle object 𝒪 is a quasi-isomorphism at a strictly perfect source.

## Watch for

The middle complex in the proof is a K-injective resolution of 𝒪[0] with its augmentation, not the chosen K-injective model. Nothing is assumed of M. The derived category is the one of the local instance `HasDerivedCategory.standard`. SGA 6 I 7.7 is more general than `isIso_derivedTensorDualToSheafHom_of_isPerfect`.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 7.7 | `isIso_derivedTensorDualToSheafHom_of_isPerfect` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedCompositionPerfect.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
