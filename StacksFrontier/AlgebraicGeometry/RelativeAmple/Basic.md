# Relative ampleness and quasi-affine morphisms

Module `StacksFrontier.AlgebraicGeometry.RelativeAmple.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X → S` and an invertible module L, `IsRelativelyAmple` requires quasi-compactness of f and ampleness of the pullback of L to `f⁻¹(V)` for every affine open `V ⊆ S`. The two conditions are exposed by `IsRelativelyAmple.quasiCompact` and `IsRelativelyAmple.isAmple_preimage`.

For `L ≃ 𝒪_X`, `tensorPowModuleIsoUnitModule` identifies all integer powers with `𝒪_X`, and `unitLikeTensorPowBasis` transports the basis 1. The powerwise criterion then gives `isQuasiAffine_iff_isAmple_of_iso_unitModule`. Under a scheme morphism the pullback of the structure module is the structure module (`pullbackUnitModuleIso`).

Consequently `isRelativelyAmple_unitModule_iff` characterizes relative ampleness of `𝒪_X` by quasi-affineness of all affine preimages. Each quasi-affine preimage is quasi-compact, so `quasiCompact_of_forall_isQuasiAffine_preimage` supplies the quasi-compactness in the reverse implication without a separate assumption.

The module docstring also announces an unfolding lemma for the definition and an example showing the predicate is satisfiable; neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01VH](https://stacks.math.columbia.edu/tag/01VH) | `IsRelativelyAmple` |  |
| [0891](https://stacks.math.columbia.edu/tag/0891) | `isRelativelyAmple_unitModule_iff` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 5.1.2 | `isQuasiAffine_iff_isAmple_of_iso_unitModule` | more general |
| EGA | II 5.1.4 | `isQuasiAffine_iff_isAmple_of_iso_unitModule` | special case |
| EGA | II 6.6.13 | `isQuasiAffine_iff_isAmple_of_iso_unitModule` | more general |
| EGA | II 4.6.1 | `IsRelativelyAmple` |  |
| EGA | II 5.1.6 | `isRelativelyAmple_unitModule_iff` | (a) <=> (c') |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeAmple/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 9 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.RelativeAmple.isRelativelyAmple_iff`, `Stacks.RelativeAmple.isRelativelyAmple_unitModule_id`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
