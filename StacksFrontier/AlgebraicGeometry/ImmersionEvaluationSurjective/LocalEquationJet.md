# The local equation modulo the square of the maximal ideal

Module `StacksFrontier.AlgebraicGeometry.ImmersionEvaluationSurjective.LocalEquationJet`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Fix a sectionwise trivialization of M on `V ⊆ X` and `x ∈ V`. For `u ∈ M(V)`, the resulting stalk isomorphism `𝒪_(X, x) ≃ M_x` takes the germ of the local equation `triv t (𝟙 V) u` (the coefficient of u against the basis section of the trivialization) to the germ of u (`Stacks.LocalEquationJet.stalkEquiv_germ_triv`). Thus `u_x ∈ 𝔪_x²M_x` exactly when the germ of the local equation lies in `𝔪_x²` (`mem_maximalSqSmul_iff_germ_triv_mem`). The same comparison for a global section, with local equation `trivTop t s`, is `Γgerm_mem_maximalSqSmul_iff`.

The proof writes u as its local equation times the basis section. Taking germs gives the first formula, and the linear stalk isomorphism carries `𝔪_x²` to `𝔪_x²M_x`. For a global section one first restricts to V.

The comparison of local equations from two trivialization formalisms that the module docstring announces is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ImmersionEvaluationSurjective/LocalEquationJet.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.LocalEquationJet.mem_maximalIdealSq_iff_of_span_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
