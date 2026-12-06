# Descent of general smoothness for a linear system

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniFieldBaseChangeDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`forGeneral_smooth_specializedDivisor_of_forGeneral_baseChangeAlgebraicClosure` descends general smoothness of the divisors `H_v` from the situation base changed to `k̄ = AlgebraicClosure k` to the situation over `k`: if `H_w` is smooth for general `w`, so is `H_v`. The nonempty open of `𝔸^r_k` comes from `AffineSpace.exists_nonempty_preimage_map_le`, applied to the preimage of the given open under `parameterBaseReindex`, which matches the two index sets along `dim_{k̄} (k̄ ⊗_k V) = dim_k V`. For an extension `F/k` and an `F`-point of that open, the divisor is read over the algebraic closure of `F`, made an extension of `k̄` by `IsAlgClosed.lift`; there it is the base change of the divisor over `F` (`exists_isPullback_specializedDivisor_baseChangeFamily`), and `smooth_of_isPullback_spec_algebraMap` descends smoothness along the faithfully flat extension.

For `X` smooth over `k`, `ψ` generating `L` and the immersion hypothesis at a basis indexed by `Fin (m + 1)`, `forGeneral_smooth_specializedDivisor_of_basis` combines this with the algebraically closed case. When `dim_k V = 0`, `forGeneral_smooth_specializedDivisor_of_finrank_eq_zero` uses smoothness alone: the specialized section is the empty sum, and `specializedDivisor_eq_bot_of_finrank_eq_zero` (through `zeroScheme_zero`) makes its zero scheme the ideal `⊥`, that is, all of `X_F`. The main theorem `forGeneral_smooth_specializedDivisor` (Tag 0FD6) assumes smoothness, generation and the immersion hypothesis at every basis indexed by some `Fin (m + 1)`, and splits into the two cases; no hypothesis that `k` be algebraically closed is made.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniFieldBaseChangeDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
