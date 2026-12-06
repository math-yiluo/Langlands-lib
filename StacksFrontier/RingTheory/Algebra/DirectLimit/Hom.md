# Algebra maps and isomorphisms over directed colimits

Module `StacksFrontier.RingTheory.Algebra.DirectLimit.Hom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be the directed colimit of A-algebras Rᵢ. The theorem `Algebra.TensorProduct.exists_of_directLimit` (proved as `Stacks.DirectLimit.AlgebraMapDescent.solution`) gives four descent criteria for algebra maps after scalar extension.

If B is finite type, two maps B→C that become equal over R are equal after extension to some Rᵢ. If C is finite type and a map B→C becomes surjective over R, it is surjective after extension to some Rᵢ. If C is finitely presented, every R-algebra map R⊗ₐC→R⊗ₐB descends to an Rᵢ-algebra map vᵢ : Rᵢ⊗ₐC→Rᵢ⊗ₐB with v ∘ (gᵢ⊗1) = (gᵢ⊗1) ∘ vᵢ, where gᵢ : Rᵢ → R are the colimit maps. Finally, if B is finite type and C finitely presented, a map B→C becoming bijective over R becomes bijective at a stage.

Finite generation lets one choose a common stage for finitely many generator identities or preimages. Finite presentation lets one enforce the finitely many defining relations at a later stage. In the last criterion the same mechanism descends an inverse and its identities.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05N8](https://stacks.math.columbia.edu/tag/05N8) | `exists_of_directLimit` | The four items are the four conjuncts, each carrying only its own finiteness hypothesis. `B ⊗_A R` is `R ⊗[A] B` and `u ⊗ 1` is `Algebra.TensorProduct.lTensor`; `R = colim_i R_i` is bijectivity of `DirectLimit.Algebra.lift`, as in `00QN`; item (3)'s `v = v_i ⊗ 1` is the commuting square with the comparison maps `rTensor _ (g i)`. See the module docstring. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Algebra/DirectLimit/Hom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 25 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.DirectLimit.AlgebraMapDescent.rTensor_transition_self`, `Stacks.DirectLimit.AlgebraMapDescent.transition_self`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
