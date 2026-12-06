# Pullback of a tensor product of sheaves

Module `StacksFrontier.AlgebraicGeometry.PullbackTensor.StalkFormula`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : X → Y` of ringed spaces, `Stacks.RingedSpace.pullbackStalkFormula'` identifies a stalk of a pulled-back module G with extension of scalars of `G_(f(x))` along `𝒪_(Y, f(x)) → 𝒪_(X, x)`. `pullbackStalkFormula` expresses the formula with the stalk module structures used in the tensor comparison. The carrier, ring, and module universes coincide.

The stalkwise criterion then shows `f^*(A ⊗ B) → f^*A ⊗ f^*B` is invertible (`isIso_comparison`), with no flatness hypothesis. `pullbackTensorIsoApp` packages the isomorphism, and `pullbackTensorIsoApp_hom` identifies its forward map with the comparison.

The module docstring also lists `Stacks.RingedSpace.isIso_comparisonNatTrans_app`, which the file does not contain.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 4.3.1 | `pullbackStalkFormula'` |  |
| EGA | 0 6.7.2 | `pullbackStalkFormula'` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PullbackTensor/StalkFormula.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
