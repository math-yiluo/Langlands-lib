# Reduction to rational singularities by Frobenius

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.InseparableReduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.SeparableGoUp.exists_algebraMap_eq_pow_of_isPurelyInseparable'` treats an integral extension of domains `A ⊆ B` with `A` integrally closed of prime characteristic `p`. If the extension of fraction fields is purely inseparable of degree `p`, every `sᵖ` for `s ∈ B` comes from `A`: the minimal polynomial over the smaller field gives the `p`-th power in that field, and integral closedness puts it in `A`. The unprimed variant uses the canonical fraction fields for a faithful algebra.

`isReductionToRationalSingularitiesPossible_of_frobenius` takes a regular local domain `R` of dimension two and characteristic `p`, complete for its maximal ideal, and a module-finite faithful `R`-algebra `B` that is a normal domain. Assume `sᵖ ∈ R` for every `s ∈ B`, `DefinesRationalSingularity R` (vanishing of `H¹(X, 𝒪_X)` on all normal modifications of `Spec R`) and `IsDominatedByFiniteOverBase R B`. It proves `IsReductionToRationalSingularitiesPossible B`: a uniform bound on the lengths of `H¹(Y, 𝒪_Y)` over normal modifications `Y` of `Spec B`. The Frobenius splitting gives a fixed nonzero `c ∈ R` annihilating the cohomology of the dominating modifications; the uniform bound on `c`-torsion and the growth of length along domination give the result. `isReductionToRationalSingularitiesPossible_of_isPurelyInseparable_of_frobenius` supplies the power hypothesis from fraction fields purely inseparable of degree `p`, leaving both geometric inputs as hypotheses.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/InseparableReduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SeparableGoUp.isReductionToRationalSingularitiesPossible_integralClosure_of_frobenius`, `IntermediateField.eq_bot_or_eq_top_of_finrank_prime`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
