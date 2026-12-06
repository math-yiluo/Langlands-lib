# Coherence under restriction to an open immersion

Module `StacksFrontier.AlgebraicGeometry.ReflexiveOpenEquivalence.RestrictStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open immersion into a locally Noetherian scheme, `isCoherent_restrict_of_isOpenImmersion` shows that restriction of a coherent module sheaf is coherent. The claim applies to arbitrary open immersions, not just literal inclusions of open subschemes. The proof identifies the restriction with the pullback along the immersion, whose source is again locally Noetherian, and uses coherence of pullbacks. The module docstring also announces preservation of reflexivity, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ReflexiveOpenEquivalence/RestrictStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ReflexiveModules.isReflexive_restrict_of_isOpenImmersion`, `Stacks.AlgebraicGeometry.ReflexiveModules.module_isReflexive_modStalk_restrict`, `Stacks.AlgebraicGeometry.ReflexiveModules.pushforwardIsoRestrictInverse`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
