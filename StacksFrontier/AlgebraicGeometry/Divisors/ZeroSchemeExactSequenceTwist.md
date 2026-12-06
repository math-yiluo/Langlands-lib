# Pullback and tensor operations for zero-scheme sequences

Module `StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequenceTwist`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The local instances `schemeModulesMonoidal` and `schemeModulesSymmetric` put on the 𝒪_X-modules of a scheme the monoidal and symmetric structure of the tensor product sheaf (Tag 01CA); `M ⊗ -` and `M ◁ g` below refer to it.

For a morphism i : Z → X and a module map g : A → B, `comp_unit_eq_zero_of_pullback_eq_zero` uses naturality of the adjunction unit to show that i^*g = 0 implies g ≫ (B → i_* i^* B) = 0. `pullback_eq_zero_of_comp_unit_eq_zero` gives the converse when i is a closed immersion: there the unit is an epimorphism and i_* is faithful (Tag 08KS).

For an arbitrary module M, `preservesZeroMorphisms_tensorLeft` and `preservesFiniteColimits_tensorLeft` show that M ⊗ - preserves zero morphisms and finite colimits (right exactness, Tag 05NB). `pullback_whiskerLeft_eq_zero'` deduces h^*(M ◁ g) = 0 from h^*g = 0 through the natural isomorphism h^*(M ⊗ -) ≅ h^*M ⊗ h^*(-) of Tag 01CD. For a closed immersion i, `essImage_tensor_pushforward'` shows that M ⊗ i_*N is a direct image along i, by the closed-immersion projection formula and the symmetry. None of these needs M to be flat or invertible.

The module docstring announces the twisted short exact sequence 0 → M → M ⊗ L → i_* i^*(M ⊗ L) → 0 for a regular section of an invertible L, the cokernel identification behind it and the variants for an invertible M; the file contains none of them, only the inputs listed above.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 12.9 | `preservesFiniteColimits_tensorLeft` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/ZeroSchemeExactSequenceTwist.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 10 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
