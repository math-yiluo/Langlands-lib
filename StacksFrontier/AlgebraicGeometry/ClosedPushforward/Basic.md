# Full faithfulness and the essential image of closed pushforward

Module `StacksFrontier.AlgebraicGeometry.ClosedPushforward.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed quotient morphism of ringed spaces, `fullyFaithfulModulePushforward` shows that pushforward of modules is fully faithful. `modulePushforward_essImage_iff` identifies its essential image: a module on the target comes from the source exactly when every section of the kernel ideal annihilates every module section on the same open. These are the second and third assertions of Tag 08KS, with no quasi-coherence assumption; exactness of the pushforward is not proved here.

The pushforward first takes values in modules over the pushed-forward source ring, and then restricts scalars along the locally surjective structure-sheaf map. Pushforward to the pushed ring is fully faithful and essentially surjective, using that pulling back the image open of an open of the source recovers that open. Restriction of scalars along the quotient is fully faithful, with essential image described by annihilation by the kernel.

For a closed immersion of schemes, `fullyFaithfulPushforward` and `pushforward_essImage_iff` specialize these results. The unit `M → i_*i^*M` is an isomorphism if the kernel annihilates `M` (`isIso_unit_app_of_smul_eq_zero`), and is always an epimorphism (`epi_unit_app`). For the latter, its image is a submodule of a direct image, hence is annihilated by the kernel and is itself in the essential image. Fullness and adjunction show that the inclusion of this image is split epi, forcing the unit to be epi.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08KS](https://stacks.math.columbia.edu/tag/08KS) | `fullyFaithfulModulePushforward` | full faithfulness |
| [08KS](https://stacks.math.columbia.edu/tag/08KS) | `modulePushforward_essImage_iff` | the essential image |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedPushforward/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 17 are kept. The 1 left out are not needed by the results for which the extract is made: `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.mem_kernelIdeal_iff_mem_ker_structureSheafHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
