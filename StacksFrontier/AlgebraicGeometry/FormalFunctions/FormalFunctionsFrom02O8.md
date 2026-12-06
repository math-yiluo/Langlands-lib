# Cohomology of ideal-power quotients from Rees finiteness

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.FormalFunctionsFrom02O8`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X → Spec A`, `cohomologyBaseEquiv` is the identity on the underlying cohomology group, identifying its two `A`-actions because the algebra maps to global functions agree. `mem_pow_smul_top_cohomologyOverBase` and `range_cohomologyOverBaseMap_le_pow_smul_top` transfer ideal-power bounds along that identification. `ker_cohomology_idealPowerMultiple_eq` transfers the stated kernel equality to cohomology over the global section ring; scalar restriction does not change the kernel as a set.

Let `A` be Noetherian, `f` proper, `I ⊆ A` an ideal, `F` coherent, and `p ≥ 0`. Assuming Rees finiteness for cohomology of the ideal-power systems for all such proper and coherent inputs and all degrees, `exists_uniform_bound_cohomology_idealPowerQuotient_of_02O8` gives a uniform `c`. For `n ≥ c`, the kernel of `Hᵖ(X, F) → Hᵖ(X, F/IⁿF)` lies in `Iⁿ⁻ᶜHᵖ(X, F)`. The quotient cohomology tower is Mittag-Leffler, and for `k ≥ n + c` the image of `Hᵖ(X, F/IᵏF) → Hᵖ(X, F/IⁿF)` is the image of `Hᵖ(X, F)`. The proof feeds the transferred image and kernel bounds, obtained in every degree from the uniform bound for the ideal-power system, into the ideal-power quotient comparison. Rees finiteness is a hypothesis of this declaration. The comparison isomorphism of Tag 02OC derived from Rees finiteness, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/FormalFunctionsFrom02O8.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.FormalFunctions.exists_formalFunctionsEquiv_of_02O8`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
