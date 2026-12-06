# Two degree-zero localization models for twists

Module `StacksFrontier.AlgebraicGeometry.TwistAwayBridge.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be graded by 𝒜 : ℕ → Submodule R A and f ∈ 𝒜 d. `localizedAwayEquiv f` identifies the localized module `LocalizedModule.Away f A` with the localized ring `Localization.Away f`, linearly over the localized ring, and sends the fraction x / fᵏ to x / fᵏ (`localizedAwayEquiv_mk`).

`twistAwayEquiv`: the degree-zero localization of the twist A(t), `GradedModuleDegreeZeroLocalization 𝒜 (twistGrading 𝒜 t) f`, is isomorphic over the degree-zero localization A₍f₎ to `twistAway 𝒜 f d t`, the submodule of the localized ring spanned by fractions x / fⁿ with x of degree nd + t; on elements it is `localizedAwayEquiv f` (`twistAwayEquiv_apply_val`). No hypothesis f ≠ 0 or d > 0 is needed.

The two inclusions are `localizedAwayEquiv_mem_twistAway` and `exists_mem_of_mem_twistAway`, each proved on spanning sets. A numerator of negative degree is zero (`mk_mem_twistAway`), and when the spanning set uses another degree e ≠ d of f, f must be zero, so the fraction vanishes (`mk_eq_zero_of_den_eq_zero`). The module docstring states these two inclusions as a single equivalence, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistAwayBridge/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TwistAwayBridge.mem_twistAway_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
