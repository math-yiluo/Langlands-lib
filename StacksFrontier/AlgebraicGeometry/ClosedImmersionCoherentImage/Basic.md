# Coherence of the pushforward of an ideal sheaf

Module `StacksFrontier.AlgebraicGeometry.ClosedImmersionCoherentImage.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isCoherent_pushforward_unit`: if `i : W → X` is a closed immersion of schemes and `X` is locally Noetherian, then `i_*𝒪_W` is coherent. The comorphism `unitToPushforwardUnit i : 𝒪_X → i_*𝒪_W` is an epimorphism (`epi_unitToPushforwardUnit`), and its target is quasi-coherent for any affine morphism (`isQuasicoherent_pushforward_unit`). It is therefore a quasi-coherent quotient of the coherent sheaf `𝒪_X`, so [Tag 01Y1](https://stacks.math.columbia.edu/tag/01Y1) applies.

`isCoherent_pushforward_submodule_unit`: for a quasi-coherent submodule `I ⊆ 𝒪_W`, the pushforward `i_*I` is coherent. It is quasi-coherent because a closed immersion is affine, and it embeds in `i_*𝒪_W` because pushforward is a right adjoint and preserves monomorphisms; the submodule part of the coherence criterion concludes. This is a degree-zero case of [Tag 01Y6](https://stacks.math.columbia.edu/tag/01Y6), limited to the structure sheaf and its quasi-coherent submodules along closed immersions. It does not treat higher direct images.

The module docstring also lists a result removing the coherence conjunct from the dévissage's remaining obligation; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedImmersionCoherentImage/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.ClosedImmersionCoherentImage.HasKilledIdealCoproductSubOf`, `AlgebraicGeometry.ClosedImmersionCoherentImage.hasKilledIdealCoproductSub_of_sub`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
