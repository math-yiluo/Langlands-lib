# Quasi-coherence and the affine comparison for derived sheaf Hom with exact support

Module `StacksFrontier.AlgebraicGeometry.Duality.RightAdjointLemmas.ExactSupportQuasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a pseudo-coherent closed immersion i : Z → X, `derivedSheafHomExactSupport_mem_derivedCategoryBPlus` shows that Rℰom(𝒪_Z, −) takes bounded-below objects with quasi-coherent cohomology to objects with the same properties on Z. Boundedness below follows by computing on a bounded-below injective resolution. For quasi-coherence, use the exact closed-immersion pushforward: it reflects quasi-coherence, and identifies the pushforward of the result with derived internal Hom out of Ri_*𝒪_Z. The file identifies this input with the pushforward structure module in degree zero and proves its pseudo-coherence from that of i.

In the affine case, let A → B induce a closed immersion. The isomorphism `affineDerivedPushforwardTildeIso` compares derived pushforward after sheafification with sheafification after restriction of scalars. Taking adjoints gives `affineDerivedSheafHomComparison`, from the derived sheafification of RHom_A(B, L) to Rℰom(𝒪_Z, L̃). Its component is the adjoint transpose of the sheafified counit via the pushforward comparison.

The theorem `isIso_affineDerivedSheafHomComparison_app` makes this component invertible when the immersion is pseudo-coherent and L is bounded below. Both sides have quasi-coherent cohomology; on morphisms from affine derived sheafifications the map is a composite of the adjunction bijections and the affine comparisons. Full faithfulness and essential surjectivity of derived sheafification then give invertibility. The locally Noetherian variant supplies pseudo-coherence for this affine comparison.

These are the two parts of Tag 0A78 at the standard derived-category model. The affine map is defined on all objects, but its invertibility is shown for bounded-below inputs. The locally Noetherian case of part (1), which the module docstring announces, is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A78](https://stacks.math.columbia.edu/tag/0A78) | `derivedSheafHomExactSupport_mem_derivedCategoryBPlus` | part (1) |
| [0A78](https://stacks.math.columbia.edu/tag/0A78) | `isIso_affineDerivedSheafHomComparison_app` | part (2) |
| [0A78](https://stacks.math.columbia.edu/tag/0A78) | `isIso_affineDerivedSheafHomComparison_app_of_noetherian` | part (2) for a locally Noetherian target |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/ExactSupportQuasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 14 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.derivedSheafHomExactSupport_mem_derivedCategoryBPlus_of_noetherian`, `AlgebraicGeometry.derivedCategoryBPlus_tilde_mapDerivedCategory_obj`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
