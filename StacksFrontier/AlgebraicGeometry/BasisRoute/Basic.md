# Ampleness from a nonvanishing basis on an ambient scheme

Module `StacksFrontier.AlgebraicGeometry.BasisRoute.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes `j : X' ⟶ X` that is a topological embedding with `X'` quasi-compact, and an invertible `𝒪_X`-module `L` whose nonvanishing opens `X_s` (for `s` a global section of a positive tensor power) form a basis of the topology of `X`, `isAmple_pullbackModule_of_isBasisNonvanishing` shows that `j^*L` is ample. The proof pulls the basis back to `X'`, refines it to a basis of affine `X'_s`, and applies the ampleness criterion on the quasi-compact `X'`. Neither ampleness of `L` nor quasi-compactness of `X` is assumed.

For an immersion `i : X ⟶ P`, an open `W` of `P` on which the nonvanishing opens of an invertible `M` form a basis, with `i⁻¹ᵁ W` quasi-compact, and `e : L ≅ i^*M`, `isAmple_restrict_of_immersion_of_isBasisNonvanishing` shows that the restriction of `L` to `i⁻¹ᵁ W` is ample. `HasRelativeBasisImmersion f L` asks for `p : P ⟶ S`, such an `M` whose nonvanishing opens form a basis on `p⁻¹ᵁ V` for every affine open `V` of `S`, and an immersion `i` with `i ≫ p = f` and `L ≅ i^*M`. For quasi-compact `f : X ⟶ S`, `isRelativelyAmple_of_hasRelativeBasisImmersion` deduces that `L` is relatively ample, by the local result at `W = p⁻¹ᵁ V`; `P ⟶ S` need not be quasi-compact.

The module docstring also announces that the relative twist-immersion hypothesis implies this one and forces `P ⟶ S` to be quasi-compact; neither is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.5.2 | `isAmple_pullbackModule_of_isBasisNonvanishing` | partial |
| EGA | II 4.6.13 | `isAmple_pullbackModule_of_isBasisNonvanishing` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/BasisRoute/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 4 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.RelativeAmpleBasisRoute.hasRelativeBasisImmersion_of_hasRelativeTwistImmersion`, `Stacks.RelativeAmpleBasisRoute.isRelativelyAmple_of_exists_hasRelativeBasisImmersion_tensorPowModule`, `Stacks.RelativeAmpleBasisRoute.isRelativelyAmple_of_relativeTwistImmersion`, `Stacks.RelativeAmpleBasisRoute.quasiCompact_of_hasRelativeTwistImmersion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
