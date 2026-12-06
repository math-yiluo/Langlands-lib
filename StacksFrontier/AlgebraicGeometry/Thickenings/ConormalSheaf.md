# Pullback maps between ideal sheaves in a commutative square

Module `StacksFrontier.AlgebraicGeometry.Thickenings.ConormalSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of ringed spaces `i : Z ⟶ Z'`, the ideal sheaf `I` is the kernel of the structure-sheaf map `𝒪_{Z'} ⟶ i_* 𝒪_Z`, and `idealSheafι i` is its inclusion into `𝒪_{Z'}`. Consider a commutative square `i ≫ k = f ≫ j` with `j : W ⟶ W'`, `f : Z ⟶ W` and `k : Z' ⟶ W'`, and let `J` be the ideal sheaf of `j`.

`idealSheafι_comp_structureSheafModuleHom` shows that `J` is killed by `𝒪_{W'} ⟶ (i ≫ k)_* 𝒪_Z`, since that map factors through `𝒪_{W'} ⟶ j_* 𝒪_W`. Transposing along `k^* ⊣ k_*`, `pullbackIdealSheaf_comp_eq_zero` shows that the composite `k^* J ⟶ k^* 𝒪_{W'} ⟶ 𝒪_{Z'} ⟶ i_* 𝒪_Z` vanishes. The universal property of the kernel then gives `idealSheafMap : k^* J ⟶ I`, and the `simp` lemma `idealSheafMap_comp_ι` states that its composite with the inclusion of `I` is `k^*` of the inclusion of `J` followed by `k^* 𝒪_{W'} ⟶ 𝒪_{Z'}`; since the inclusion is a monomorphism, this determines `idealSheafMap`. This is the step `g^♯(I') ⊆ I` of the proof of Tag 01R4.

The module docstring also announces the conormal sheaf, the induced map of conormal sheaves and its application to Tag 04F7; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Thickenings/ConormalSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 5 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.ClosedImmersion.conormalSheaf`, `Stacks.ClosedImmersion.conormalSheafMap`, `Stacks.ClosedImmersion.conormalSheafMap_comp_pullback_ι`, `Stacks.ClosedImmersion.pullbackCompIso`, `Stacks.Thickenings.schemeConormalSheaf`, `Stacks.Thickenings.toShHom_universalFirstOrderThickeningMap_inclusion`, `Stacks.Thickenings.universalConormalSheafMap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
