# Finiteness of cohomology of the ideal-power system

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.ReesCohomologyFiniteReduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Noetherian commutative ring A, an ideal I, a proper scheme X over Spec A, a coherent module F and p ≥ 0, `Stacks.Cohomology.FormalFunctions.isCohomologyReesFinite` gives finiteness of ⊕ₙ Hᵖ(X,IⁿF) over the Rees algebra ⊕ₙ Iⁿ. It is `isCohomologyReesFinite_of_isCoherent` with its hypothesis supplied by `isCohomologyReesFiniteOfGradedModule`: finiteness of ⊕ₙ Hᵖ(X, Mₙ) over ⊕ₙ Iⁿ for every graded module M over ⊕ₙ (I𝒪_X)ⁿ that is of finite type, with quasi-coherent pieces and zero negative pieces.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02O8](https://stacks.math.columbia.edu/tag/02O8) | `isCohomologyReesFinite` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 3.3.2 | `isCohomologyReesFinite` |  |
| EGA | III 4.1.7.12 | `isCohomologyReesFinite` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/ReesCohomologyFiniteReduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
