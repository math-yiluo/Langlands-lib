# The normalization morphism over a normal open

Module `StacksFrontier.AlgebraicGeometry.NormalProperModel.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Both results assume that every quasi-compact open of X has finitely many irreducible components, the witness supplied to `X.stacksNormalization`.

`AlgebraicGeometry.Scheme.isIso_normalization_restrict_of_isNormalRing` requires X reduced and U ⊆ X affine with Γ(X,U) normal. Over U the normalization morphism is the spectrum map of the inclusion of Γ(X,U) into its integral closure in the total ring of fractions; normality makes that inclusion bijective ([034M](https://stacks.math.columbia.edu/tag/034M)).

`AlgebraicGeometry.Scheme.isIso_normalization_restrict_of_isNormal` only requires the open W ⊆ X itself to be normal. For reduced X, apply the affine result on a cover of W and use locality of isomorphisms on the target. In general use invariance of normalization under reduction ([035O](https://stacks.math.columbia.edu/tag/035O)) and the fact that the reduction immersion restricts to an isomorphism on the reduced open W. No properness or finite-type hypothesis is used, and no proper model is constructed here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NormalProperModel/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 4 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.exists_isOpenImmersion_normalization_of_isNormal`, `AlgebraicGeometry.exists_normal_properVariety_model`, `AlgebraicGeometry.finite_irreducibleComponents_of_isIntegral`, `AlgebraicGeometry.isFinite_normalization_of_isVariety`, `AlgebraicGeometry.isJapaneseScheme_of_isNagataScheme`, `AlgebraicGeometry.isJapaneseScheme_of_isVariety`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
