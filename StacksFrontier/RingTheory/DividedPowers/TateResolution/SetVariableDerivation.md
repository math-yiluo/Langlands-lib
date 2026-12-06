# Extending a graded derivation to a family of variables

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.SetVariableDerivation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` and `C` be strictly graded-commutative ℕ-graded `R`-algebras with divided powers `γ` and `δ` on their positive even parts.

## Main definitions and results

- `IsSetVariableExtension Aᵢ γ Cᵢ δ ι T d hd` says that `C` is obtained from `A` by adjoining variables `T j` of one positive degree `d`: the coefficient map `ι : A →ₐ[R] C` is injective and preserves degrees and divided powers, each `T j` lies in degree `d`, the finite variable stages cover `C`, and (`successor`) adding one variable to a finite stage is, as a graded ring with divided powers, the odd square-zero extension or the even divided power extension of that stage. The coefficients may have positive degrees.
- `existsUnique_gradedDerivation_setVariableExtension`: given such a presentation, an `R`-linear graded derivation `dA` of `A` compatible with `γ` (`IsGradedDerivation`, `IsCompatibleWithDifferential`), and values `ev j` in degree `d - 1` of `A`, there is a unique `R`-linear `D` on `C` that is a graded derivation compatible with `δ`, with `D (ι a) = ι (dA a)` and `D (T j) = ι (ev j)`. No cycle condition on the `ev j` and no condition `D ∘ D = 0` is involved.
- `finiteVariableStages_directedColimit_addHom`: if the finite stages cover `C`, additive maps out of the stages into an abelian group that agree wherever their arguments agree glue to a unique additive map on `C`.
- `map_smul_of_graded_leibniz`: an additive map that kills degree zero and satisfies the signed Leibniz rule on homogeneous elements is `R`-linear; `gradedDerivationToLinearMap` and `isGradedDerivation_toLinearMap` package it as a graded derivation.
- `mem_grade_of_map_mem_grade` and `mem_positiveEvenPart_of_map_mem_positiveEvenPart`: an injective degree-preserving algebra map reflects degrees and the positive even part; `IsSetVariableExtension.gradedPart_mem_finiteVariableStage`: a finite stage contains the homogeneous components of its elements.

The derivation is built stage by stage over finite sets of variables, by induction adding one variable through the odd or even one-variable extension given by `successor`. The stagewise maps agree because a stage derivation is determined by its values on coefficients and variables, and they are glued as additive maps, since the `R`-algebra structure of a stage is supplied abstractly and need not restrict that of `C`; linearity is recovered afterwards from the Leibniz rule.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0F4I](https://stacks.math.columbia.edu/tag/0F4I) | `finiteVariableStages_directedColimit_addHom` | directed colimit of finite stages, additively |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/SetVariableDerivation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 52 declarations of the source file 51 are kept. The 1 left out are not needed by the results for which the extract is made: `DividedPowers.TateResolution.mk_coe_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
