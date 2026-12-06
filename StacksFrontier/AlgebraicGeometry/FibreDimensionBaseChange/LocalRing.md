# The dimension formula for a flat morphism of locally Noetherian schemes

Module `StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.LocalRing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a flat morphism `φ : A ⟶ B` of locally Noetherian schemes and a point `a` of `A`, `AlgebraicGeometry.ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat` gives `dim 𝒪_{A,a} = dim 𝒪_{B,φ(a)} + dim 𝒪_{A_{φ(a)},a}`, where the point of the fibre is `φ.asFiber a`. Dimensions are Krull dimensions in `WithBot ℕ∞`.

The stalk map is flat and local. The proof applies the imported dimension formula for a flat local homomorphism of Noetherian local rings, identifying its closed fibre ring with the local ring of the scheme-theoretic fibre by the imported `quotientStalkEquivFiberStalk`.

The comparison of local rings of fibres under base change announced in the module docstring is not in this file.

References: Tag 00ON.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 13.2.4 | `ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat` | special case |
| EGA | IV 14.2.1 | `ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat` | special case |
| EGA | IV 21.10.7 | `ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat` | special case |
| EGA | IV 5.5.2 | `ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FibreDimensionBaseChange/LocalRing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 1 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
