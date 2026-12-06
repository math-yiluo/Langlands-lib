# Finite presentation at the first stage of dévissage

Module `StacksFrontier.RingTheory.Flat.DevissageElementaryNeighborhood`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a complete dévissage of `N/S/R` (namespace `Module.CompleteDevissage`), write `Aᵢ`, `Bᵢ`, `Mᵢ` for the upper algebras, lower algebras and modules. `upperAlgebra_finitePresentation` proves finite presentation of each `Aᵢ₊₁` over `R` by composing the smooth, hence finitely presented, lower algebra `Bᵢ` with the finitely presented transition `Bᵢ → Aᵢ₊₁`. If `S` is finitely presented over `R`, `initialUpperAlgebra_finitePresentation` handles `A₀`, and `left_finitePresentation` shows that each `Bᵢ → Aᵢ` is finitely presented, since `Aᵢ` is finitely presented and `Bᵢ` of finite type over `R`.

Assuming `S` finitely presented over `R`, `finitePresentation_iff_initial_over_upper` identifies finite presentation of `N` over `S` with that of `M₀` over `A₀`, and `finitePresentation_iff_initial_over_lower` with that of `M₀` over `B₀`. Both use invariance of finite presentation under restriction along a finite, finitely presented ring map; the first also uses `N ≅ M₀` and surjectivity of `S → A₀`.

The module docstring speaks of an equivalence with finite presentation at every stage; only the two equivalences at the first stage are in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05HY](https://stacks.math.columbia.edu/tag/05HY) | `upperAlgebra_finitePresentation` | finite presentation of the upper algebras after the first |
| [05HY](https://stacks.math.columbia.edu/tag/05HY) | `initialUpperAlgebra_finitePresentation` | finite presentation of the first upper algebra |
| [05HY](https://stacks.math.columbia.edu/tag/05HY) | `left_finitePresentation` | finite presentation of the maps in the dévissage |
| [05HY](https://stacks.math.columbia.edu/tag/05HY) | `finitePresentation_iff_initial_over_upper` | equivalence of conditions (1) and (2) |
| [05HY](https://stacks.math.columbia.edu/tag/05HY) | `finitePresentation_iff_initial_over_lower` | equivalence of conditions (2) and (3) |
| [05HY](https://stacks.math.columbia.edu/tag/05HY) | `Module.CompleteDevissage.initial_finitePresentation` | finite presentation of the initial map |
| [05HY](https://stacks.math.columbia.edu/tag/05HY) | `Module.CompleteDevissage.transition_finitePresentation` | finite presentation of the transition maps |
| [05HY](https://stacks.math.columbia.edu/tag/05HY) | `Algebra.Smooth.finitePresentation` | finite presentation of the lower algebras |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/DevissageElementaryNeighborhood.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Module.CompleteDevissage.finitePresentation_iff_all_stages`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
