# A coherent annihilator near the generic point of a closed subscheme

Module `StacksFrontier.AlgebraicGeometry.ClosedPushforward.GenericAnnihilator`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be locally Noetherian, `i : Z ⟶ X` a closed immersion with `Z` integral, and `ξ` its generic point. `StalkKilledByMaximalIdeal F x` says that the stalk of `F` at `x` is killed by the maximal ideal of the local ring at `x`. The theorem `exists_coherent_annihilator_submodule_isIso_near_of_isLocallyNoetherian` starts with a coherent module `F` with `StalkKilledByMaximalIdeal F (i ξ)`. It gives a coherent submodule of `F` annihilated by the ideal of `Z` everywhere (in the sense of `AnnihilatedByKer`), whose inclusion is an isomorphism after restriction to some open neighborhood of `i ξ`.

The submodule is the annihilator of the kernel ideal inside `F`. The ideal sheaf is quasi-coherent and of finite type over the locally Noetherian base, so the annihilator is quasi-coherent, hence coherent as a submodule of a coherent module. The kernel of the local ring map at `ξ` is the maximal ideal of the stalk ring of `X` at `i ξ`, because the map is surjective and the stalk on `Z` at its generic point is a field. So every germ of the ideal sheaf at `i ξ` lies in the maximal ideal and kills the stalk of `F`; by the stalkwise description of the annihilator, its inclusion is surjective on that stalk. It is injective on all stalks, and the criterion for a morphism into a coherent module to be an isomorphism near a point where it is so on stalks gives the open neighborhood.

The module docstring presents the result under the name without the suffix `_of_isLocallyNoetherian`; only the locally Noetherian version above is in the file.



## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 8.2.1 | `isField_stalk_of_isGenericPoint` | partial |
| EGA | IV 8.1.2 | `isField_stalk_of_isGenericPoint` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedPushforward/GenericAnnihilator.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 23 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.ClosedImmersion.exists_coherent_annihilator_submodule_isIso_near`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
