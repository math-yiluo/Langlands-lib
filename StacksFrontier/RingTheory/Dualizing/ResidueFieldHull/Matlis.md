# Matlis duality over a complete Noetherian local ring

Module `StacksFrontier.RingTheory.Dualizing.ResidueFieldHull.Matlis`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R : Type u` be a Noetherian local ring that is `𝔪`-adically complete (`IsAdicComplete`), and `i : residueFieldModule R ⟶ E` an injective hull in `ModuleCat.{max u v} R`, where `Dualizing.residueFieldModule` is the residue field lifted to the module universe with the same scalars. Matlis duality sends `M` to `Hom_R(M, E)`.

## Main definitions and results

- `Dualizing.ArtinianModules R` and `Dualizing.NoetherianModules R`: the full subcategories of `ModuleCat.{max u v} R` of Artinian and of Noetherian modules.
- `Dualizing.matlisBidual R E` (the endofunctor `M ↦ Hom(Hom(M, E), E)`) and `Dualizing.matlisEvaluation R E : 𝟭 ⟶ matlisBidual R E`, the evaluation map; these need no hypothesis on `R` or `E`.
- `Dualizing.isIso_matlisEvaluation_of_isArtinian` and `Dualizing.isIso_matlisEvaluation_of_isNoetherian`: evaluation is an isomorphism at every Artinian and every Noetherian `M`.
- `Dualizing.matlisDuality : (ArtinianModules R)ᵒᵖ ≌ NoetherianModules R`, built from `Dualizing.matlisForward`, `Dualizing.matlisBackward`, `Dualizing.matlisUnitIso` and `Dualizing.matlisCounitIso`; `Dualizing.matlisDualityFunctorIso` identifies its functor, followed by the inclusion, with `linearYoneda R _` evaluated at `E`.

Proof outline. The dual of a finite module is Artinian because `E` is Artinian; an Artinian module embeds into some `Eⁿ`, so its dual is a quotient of `End_R(E)ⁿ`, which is Noetherian because `R → End_R(E)` is onto when `R` is complete. Biduality holds for `R` and, since `R → End_R(E)` is bijective, for `E`, hence for finite sums of them; it passes to a Noetherian module through a finite presentation and to an Artinian one through a copresentation `0 → M → Eⁿ → Eᵐ`, using exactness of `Hom(−, E)`. The results of `ChainConditions` are applied over `ULift R` and transported back.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08Z9](https://stacks.math.columbia.edu/tag/08Z9) | `isIso_matlisEvaluation_of_isArtinian` | biduality for modules with the descending chain condition |
| [08Z9](https://stacks.math.columbia.edu/tag/08Z9) | `isIso_matlisEvaluation_of_isNoetherian` | biduality for modules with the ascending chain condition |
| [08Z9](https://stacks.math.columbia.edu/tag/08Z9) | `matlisDuality` | anti-equivalence |
| [08Z9](https://stacks.math.columbia.edu/tag/08Z9) | `matlisDualityFunctorIso` | the anti-equivalence is induced by the Matlis dual functor |
| [08Z9](https://stacks.math.columbia.edu/tag/08Z9) | `CategoryTheory.linearYoneda` | the functor |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 2 IV 5.1 | `matlisDuality` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/ResidueFieldHull/Matlis.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 57 declarations of the source file 54 are kept. The 3 left out are not needed by the results for which the extract is made: `Dualizing.essential_map_equivalence`, `Dualizing.matlisBackwardForward_map`, `Dualizing.matlisForwardBackward_map`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
