# Faithfulness of affine direct image on quasi-coherent modules

Module `StacksFrontier.AlgebraicGeometry.ModuleLimits.AffineFaithful`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Pushforward along an affine morphism f : X ⟶ Y is faithful on quasi-coherent sheaves of modules (`Stacks.AlgebraicGeometry.ModuleLimits.affinePushforwardFaithful`, which proves the statement `AffinePushforwardFaithful`, the faithfulness half of Tag 01SB). If two morphisms of quasi-coherent modules have equal pushforwards, they agree on sections over f⁻¹(V) for every affine open V of Y. These inverse images are affine and cover X, so it suffices to compare the restrictions to each of them. On an affine scheme, morphisms of quasi-coherent modules are detected on global sections, and the helper `hom_app_eq_of_opens_eq` transports the equality of sections along an equality of opens.

The epimorphy of the counit of pullback and pushforward, the descent of finitely presented modules to a stage of a limit, and the faithfulness of the direct image over `f_* 𝒪_X`, which the module docstring announces, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ModuleLimits/AffineFaithful.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ModuleLimits.affineCounitEpi`, `Stacks.AlgebraicGeometry.ModuleLimits.exists_isFinitePresentation_pullback_iso_of_map`, `Stacks.AlgebraicGeometry.ModuleLimits.faithful_affineQuasicoherentPushforward`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
