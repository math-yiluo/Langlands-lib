# Finite presentation descends along flat local homomorphisms

Module `StacksFrontier.RingTheory.Flat.FlatStalkFinitePresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R → T be a flat local homomorphism of commutative local rings. `Module.FinitePresentation.of_isBaseChange_of_flat_of_isLocalHom` proves that an R-module M is finitely presented if there is a finitely presented T-module N and an R-linear map M → N exhibiting N as the base change of M to T (`IsBaseChange T f`). Since a flat local map is faithfully flat (`Module.FaithfullyFlat.of_flat_of_isLocalHom`), the claim follows by faithfully flat descent of finite presentation.

`Module.FinitePresentation.of_tensorProduct_of_flat_of_isLocalHom` is the case N = T ⊗[R] M, with the map m ↦ 1 ⊗ m. Neither assertion needs M to be given finitely generated beforehand. See [Stacks 05I7](https://stacks.math.columbia.edu/tag/05I7), [03C4](https://stacks.math.columbia.edu/tag/03C4) and [00HR](https://stacks.math.columbia.edu/tag/00HR).

The module docstring also announces the corresponding results for finite generation; the file does not hold them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/FlatStalkFinitePresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Module.Finite.of_isBaseChange_of_flat_of_isLocalHom`, `Module.Finite.of_tensorProduct_of_flat_of_isLocalHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
