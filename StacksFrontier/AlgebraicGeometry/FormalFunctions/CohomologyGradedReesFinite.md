# Graded Rees actions on cohomology

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.CohomologyGradedReesFinite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X → Spec A`, `I ⊆ A`, `ℐ = I·𝒪_X`, and `M` a graded module over the sheaf Rees algebra `𝓑 = ⨁_{n ≥ 0} ℐⁿ`. `gradedReesSection` sends a homogeneous Rees element of degree `k` to the global degree-`k` section determined by its coefficient in `Iᵏ`. Multiplication by this section gives `actHom`, a morphism `Mₙ ⟶ Mₙ₊ₖ`. The action identities are proved on sections, transporting along degree equalities with `pieceCast`; applying the additive cohomology functor gives the graded action `cohomologyGradedModule` on `⨁_{n ≥ 0} Hᵖ(X, Mₙ)`. `IsCohomologyReesFiniteOfGradedModule` asserts that this sum is finite over `B = ⨁_{k ≥ 0} Iᵏ`.

Assume `A` Noetherian, `X → Spec A` proper, and `F` coherent. `isCohomologyReesFinite_of_isCoherent` deduces finiteness of the Rees module of the cohomology ideal-power system, assuming that graded finiteness holds on this `X` in degree `p` for finite-type graded modules with quasi-coherent pieces and zero negative pieces. The ideal-power filtration `⨁ₙ ℐⁿF` satisfies these piece and finite-type conditions. `actHom_comp_filtrationPieceIso` compares multiplication by a Rees element on its pieces with the corresponding ideal-power multiplication; it gives a linear comparison `transferLinear` on the cohomology sums. The degreewise inverse maps prove surjectivity, so finiteness descends to the ideal-power system.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/CohomologyGradedReesFinite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 63 declarations of the source file 62 are kept. The 1 left out are not needed by the results for which the extract is made: `SheafOfModules.GradedModule.pieceCast_comp_smulSectionsHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
