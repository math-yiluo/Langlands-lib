# Eventual flatness in cartesian directed systems

Module `StacksFrontier.RingTheory.SpreadingOut.FlatModel.DirectedModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Consider a directed system of commutative ring maps `Aᵢ → Bᵢ` and `Bᵢ`-modules `Nᵢ`, with compatible maps to `R → S` and an `S`-module `M` that make these the colimits (every element has a representative, and an element that vanishes in the colimit vanishes at a later stage); the ring transition squares are pushouts and the module transitions exhibit base change. In the namespace `Module.Flat.DirectedModel`, `isPushout_colimit` and `isBaseChange_colimit` give `S ≅ R ⊗_{Aᵢ} Bᵢ` and `M ≅ S ⊗_{Bᵢ} Nᵢ` for every `i`. They use the lemmas `TensorProduct.exists_rTensor_eq_of_directed` and `TensorProduct.bijective_of_directed` on tensor products with a directed colimit.

`Module.Flat.eventually_flat_of_directed` (Stacks 02JO (3)) assumes that `S` is of finite presentation over `R`, `M` is a finitely presented `S`-module flat over `R`, every `Bᵢ` is of finite presentation over `Aᵢ` and every `Nᵢ` is finitely presented over `Bᵢ`. It gives an index `i` such that `Nⱼ` is flat over `Aⱼ` for every `j ≥ i`. The proof takes a finitely presented flat model of `(S, M)` over some `A_{i₀}` (`Module.Flat.exists_finitePresentation_model_of_directed`); by finite presentation the model's map to `S` lifts to a stage (`exists_lift_stage`), and at a later stage the algebra and module comparison maps become bijective (`exists_lTensor_bijective`, `exists_baseChange_bijective`, packaged in `exists_isStageModel` and `exists_flat_of_isStageModel`). This makes some `Nⱼ` flat over `Aⱼ`, and `flat_of_le` carries flatness to all later stages by base change.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02JO](https://stacks.math.columbia.edu/tag/02JO) | `Module.Flat.eventually_flat_of_directed` | (3) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 11.2.6 | `Module.Flat.eventually_flat_of_directed` | affine case, (ii) |
| EGA | IV 11.2.6.1 | `Module.Flat.eventually_flat_of_directed` | (ii) necessity |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/SpreadingOut/FlatModel/DirectedModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
