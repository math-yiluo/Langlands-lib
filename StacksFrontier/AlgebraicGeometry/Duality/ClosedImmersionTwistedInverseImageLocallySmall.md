# The exact-support adjunction in locally small derived categories

Module `StacksFrontier.AlgebraicGeometry.Duality.ClosedImmersionTwistedInverseImageLocallySmall`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed immersion i : Z ↪ W, `Stacks.Duality.LocallySmall.derivedSheafHomExactSupport` is the total right derived functor of sheaf Hom with exact support, from D(𝒪_W) to D(𝒪_Z) in the locally small models. `derivedModulePushforwardSheafHomExactSupportAdjunction` gives Ri_* ⊣ Rℰom(𝒪_Z,−) on all module complexes by passing the underived adjunction to the derived categories with K-injective resolutions and exact pushforward. `IsDerivedSheafHomRightAdjoint` is the predicate that a candidate functor from D_QCoh(W) to D_QCoh(Z), viewed as valued in D(𝒪_Z), is naturally isomorphic to derived sheaf Hom on bounded-below inputs. The adjunction on all module complexes is distinct from this comparison on the quasi-coherent subcategories.

The module docstring also announces the Tag 0A9X hypothesis quantified over all closed immersions, the left t-exactness of Rℰom(𝒪_Z,−), and Tag 0AA2 at this model, including the form with i^! produced for an affine source; none of these is in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A76](https://stacks.math.columbia.edu/tag/0A76) | `derivedModulePushforwardSheafHomExactSupportAdjunction` | at the locally small derived categories, the model at which the direct-sum and Brown-representability statements about D(O_X) have content; the standard-model form is RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.derivedModulePushforwardSheafHomExactSupportAdjunction, which is about a different pair of categories |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/ClosedImmersionTwistedInverseImageLocallySmall.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 5 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.Duality.LocallySmall.Tag0A9XHypothesis`, `Stacks.Duality.LocallySmall.affineHomQuasiCoherentDerivedPushforward`, `Stacks.Duality.LocallySmall.affineHomQuasiCoherentDerivedPushforward_eq_qcqsRestrictedDerivedPushforward`, `Stacks.Duality.LocallySmall.exists_isDerivedSheafHomRightAdjoint_of_fts_of_isAffine`, `Stacks.Duality.LocallySmall.hasPointwiseRightDerivedFunctor_sheafHomExactSupport`, `Stacks.Duality.LocallySmall.isBoundedBelow_derivedSheafHomExactSupport_obj`, `Stacks.Duality.LocallySmall.isDerivedSheafHomRightAdjoint_of_fts`, `Stacks.Duality.LocallySmall.isQuasicoherent_homology_derivedPushforward_of_isAffineHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
