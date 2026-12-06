# Dual-tensor description of Hom for a finite locally free module

Module `StacksFrontier.AlgebraicGeometry.InvertibleDual.FiniteLocallyFreeHomSection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X, a sheaf of modules E that is finite locally free of constant rank r (`IsFiniteLocallyFreeOfRank E r`) and an arbitrary sheaf of modules M, `isIso_tensorDualToSheafHom_of_isFiniteLocallyFreeOfRank` shows that the canonical morphism `tensorDualToSheafHom` from M ⊗ E^∨ to 𝓗om(E, M) is an isomorphism. On each member of a cover where E is free of rank r, the free presentation of E is an isomorphism and so gives E a finite dual basis; `isIso_tensorDualToSheafHom` applied to that cover then gives the isomorphism. `tensorDualIsoSheafHomOfRank` is the resulting isomorphism M ⊗ E^∨ ≅ 𝓗om(E, M), `Scheme.tensorDualIsoSheafHomOfRank` writes it with the internal Hom as `sheafHomFunctor`, and `Scheme.dualTensorIsoSheafHomOfRank` composes it with the symmetry of the tensor product to give E^∨ ⊗ M ≅ 𝓗om(E, M).

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.4.2 | `isIso_tensorDualToSheafHom_of_isFiniteLocallyFreeOfRank` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/InvertibleDual/FiniteLocallyFreeHomSection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
