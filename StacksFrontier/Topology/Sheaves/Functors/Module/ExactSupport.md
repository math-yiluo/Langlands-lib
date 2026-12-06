# Sheaf Hom with exact support along a closed quotient of ringed spaces

Module `StacksFrontier.Topology.Sheaves.Functors.Module.ExactSupport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let i : Z → X be a `ClosedQuotientMorphismOfRingedSpaces` (a closed embedding whose comorphism 𝒪_X → i_*𝒪_Z is surjective), in one universe u.

`sheafHomExactSupport` (Tag 0A75, the functor) goes from 𝒪_X-modules to 𝒪_Z-modules. It is the internal Hom F ↦ SheafHom_{𝒪_X}(i_*𝒪_Z, F) of `homSheaf`, an i_*𝒪_Z-module, followed by the descent `moduleDescend` from i_*𝒪_Z-modules on X to 𝒪_Z-modules on Z.

`modulePushforwardSheafHomExactSupportAdjunction` (Tag 0A75, the adjunction): pushforward of modules i_* is left adjoint to `sheafHomExactSupport`. It composes the adjunction of pushforward over i_*𝒪_Z with descent (`moduleDescendAdjunction`) and the adjunction between restriction of scalars along 𝒪_X → i_*𝒪_Z and `homSheaf` (`restrictScalarsHomAdjunction`, Tag 0A6F).

The functor is defined as an internal Hom, not by its sections: the file does not prove that its sections over V are the sections of F over X ∖ i(Z ∖ V) killed by the kernel ideal, as the module docstring describes them, and the adjunction does not use the surjectivity of the comorphism. The module docstring also names a definition of locally annihilated sections that the file does not contain.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A75](https://stacks.math.columbia.edu/tag/0A75) | `sheafHomExactSupport` | the functor |
| [0A75](https://stacks.math.columbia.edu/tag/0A75) | `modulePushforwardSheafHomExactSupportAdjunction` | the adjunction |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Functors/Module/ExactSupport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.modulePushforwardSheafHomExactSupportAdjunction_counit_app`, `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.modulePushforwardSheafHomExactSupportIsoHomSheaf`, `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.sectionsLocallyAnnihilatedByKernelIdeal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
