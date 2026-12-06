# Naturality of the derived tensor–Hom diagonal

Module `StacksFrontier.Homology.HomComplex.DerivedTensorHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For objects K, L, M of the derived category of modules over a commutative ring R (with `[HasDerivedCategory (ModuleCat R)]`), `derivedTensorHomDiagonal` is an alias of the canonical map `DerivedInternalHom.Model.diagonal` : K ⊗ᴸ RHom(M, L) ⟶ RHom(M, K ⊗ᴸ L). `derivedTensorHomDiagonal_natural` states, as one conjunction, that it is covariantly natural in K and L and contravariantly natural in M; the proof takes the three diagonal equations of `DerivedInternalHom.Model.canonicalMapLaws`. This statement is about the canonical morphism, without an invertibility conclusion.

The module docstring also announces a naturality result for the coevaluation K ⟶ RHom(L, K ⊗ᴸ L), which is not in the file.

Reference: Stacks Tag [0BYN](https://stacks.math.columbia.edu/tag/0BYN).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BYN](https://stacks.math.columbia.edu/tag/0BYN) | `derivedTensorHomDiagonal` |  |
| [0BYN](https://stacks.math.columbia.edu/tag/0BYN) | `derivedTensorHomDiagonal_natural` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/DerivedTensorHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `StacksDraft.DerivedHom.derivedTensorHomCoevaluation_natural`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
