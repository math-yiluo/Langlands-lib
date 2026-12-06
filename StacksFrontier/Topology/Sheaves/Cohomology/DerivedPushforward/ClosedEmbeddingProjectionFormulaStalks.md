# The projection formula for a closed embedding of ringed spaces

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.ClosedEmbeddingProjectionFormulaStalks`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a morphism of ringed spaces (`RingedSpace.{u, u}`), G a sheaf of 𝒪_X-modules and H a sheaf of 𝒪_Y-modules. `Stacks.ProjectionFormula.projectionFormulaMap'` is the canonical morphism

f_*G ⊗_{𝒪_Y} H ⟶ f_*(G ⊗_{𝒪_X} f^*H),

the adjoint transpose of the comparison of Tag 01CD followed by the counit of f^* ⊣ f_*. The file proves that it is an isomorphism, for arbitrary G and H, when the underlying map of f is a closed embedding (a homeomorphism onto a closed subset).

## Main results

- `Stacks.ProjectionFormula.projectionFormulaMap'_unit_tmul`: for any f, on an open U of Y the morphism sends the image in the sheafified tensor product of m ⊗ k, with m a section of f_*G and k a section of H over U, to the image of m ⊗ η(k) over f⁻¹U, η being the unit of f^* ⊣ f_*.
- `isZero_stalk_source_of_notMemRange`, `isZero_stalk_target_of_notMemRange` and `isIso_stalkMap_projectionFormulaMap'_of_notMemRange`: for a closed embedding and y outside the image, the stalks at y of both sides vanish (the stalk of f_*G vanishes there, and stalks of tensor products are tensor products of stalks), so the stalk map at y is invertible.
- `stalkPushforwardEquiv`: when the underlying map of f is inducing, (f_*E)_{f(x)} ≅ E_x as modules over 𝒪_{Y,f(x)}, acting on E_x through the map of stalks; `stalkPushforwardHom` is the underlying map and `stalkPushforwardEquiv_germ`, `stalkPushforwardHom_germ` and `stalkMap_ringGerm` compute on germs.
- `isIso_stalkMap_projectionFormulaMap'_of_memRange`: for an inducing f the stalk map at f(x) is invertible. With R = 𝒪_{Y,f(x)} and S = 𝒪_{X,x}, the source stalk is G_x ⊗_R H_{f(x)} and the target stalk G_x ⊗_S (S ⊗_R H_{f(x)}) (Tags 01CB and 0098), and the map is the cancellation of the base change, by the sections formula above.
- `isIso_projectionFormulaMap'_of_isClosedEmbedding`: for a closed embedding the morphism is an isomorphism, since a morphism of sheaves of modules invertible on all stalks is invertible; `projectionFormulaIso` is the resulting isomorphism. `pushforwardAt` is f_*E retyped over the other spelling of the structure sheaf.

## Watch for

Only the ordinary (underived) projection formula is proved. Tag 0B55, attached to the main results, states the derived projection formula for such f; the file proves only the first step of its proof, as the module docstring says. No local surjectivity of 𝒪_Y ⟶ f_*𝒪_X is assumed, so the counit f^*f_*G ⟶ G need not be invertible, which is why the proof goes through stalks.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B55](https://stacks.math.columbia.edu/tag/0B55) | `isIso_stalkMap_projectionFormulaMap'_of_notMemRange` | the stalk computation off the closed image: both stalks vanish there |
| [0B55](https://stacks.math.columbia.edu/tag/0B55) | `isIso_stalkMap_projectionFormulaMap'_of_memRange` | the stalk computation over a point of the image, by cancelling the base change |
| [0B55](https://stacks.math.columbia.edu/tag/0B55) | `isIso_projectionFormulaMap'_of_isClosedEmbedding` | step 1: the ordinary projection formula map is invertible for a closed embedding |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 3.4.5 | `stalkPushforwardEquiv` | special case |
| SGA | 3 VIB 11.5 | `isIso_projectionFormulaMap'_of_isClosedEmbedding` | Clause (a), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ClosedEmbeddingProjectionFormulaStalks.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
