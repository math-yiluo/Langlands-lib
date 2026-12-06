# Scalar extension of a linear system

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniFieldBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field extension `K/k` of a standing situation `D`, `baseChangeFamily` is the situation over `K` with scheme `X_K = X ×_k Spec K` (`baseChange K`), module `L_K` the pullback of `L` (`baseChangeModule`), linear system `K ⊗_k V`, and basis `baseChangeBasis`, the vectors `1 ⊗ vᵢ` reindexed by the unchanged dimension (`finrank_baseChangeFamily`). Its map `baseChangeψ` is the `K`-linear extension (`LinearMap.liftBaseChange`) of `ψ` followed by `baseChangePullbackSections`, the pullback of global sections, which is `k`-linear once `Γ(X_K, L_K)` is given its `k`-module structure through `k → K` (a local instance); it carries `1 ⊗ v` to the pullback of `ψ(v)` (`baseChangeψ_one_tmul`, `sectionOf_baseChangeFamily_basis`). `baseChangeAlgebraicClosure` is the case `K = AlgebraicClosure k`.

Hypotheses (1) and (2) of Tag 0FD6 transfer: `smooth_baseChangeFamily` (smoothness is stable under base change) and `generates_baseChangeFamily` (pulled-back generating sections generate). For `K` algebraically closed, `X` smooth over `k` and `ψ` generating `L`, `forGeneral_smooth_specializedDivisor_baseChangeFamily` gives the conclusion of Tag 0FD6 for the base-changed system: for general vectors of `(K ⊗_k V) ⊗_K K'` the divisor is smooth over `K'`. The immersion hypothesis for a basis of `K ⊗_k V` stays an explicit hypothesis; the proof applies the theorem in its form for an arbitrary basis to the base-changed situation.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniFieldBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 26 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Bertini.FamilyDivisors.baseChangeFamily_isInvertible`, `Stacks.Bertini.FamilyDivisors.baseChangePullbackSections_apply`, `Stacks.Bertini.FamilyDivisors.baseChangeψ_tmul`, `Stacks.Bertini.FamilyDivisors.smul_baseChangeGlobalSections`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
