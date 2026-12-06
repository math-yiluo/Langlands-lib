# Spreading a local-ring isomorphism to principal neighborhoods

Module `StacksFrontier.RingTheory.SpreadingOut.LocalIsomorphism.AwayIsomorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `S`, `S'` be `R`-algebras of finite presentation, `q ⊆ S`, `q' ⊆ S'` primes, `Sq`, `Sq'` any localizations at them, and `e : Sq ≃ₐ[R] Sq'`. `Algebra.FinitePresentation.exists_algEquiv_localizationAway_of_algEquiv_atPrime` (Stacks 00QS), a restatement of `Stacks.SpreadingOut.LocalIsoSplitting.solution`, gives `g ∉ q`, `g' ∉ q'` and an `R`-algebra isomorphism `S_g ≅ S'_{g'}`. In the namespace `Stacks.SpreadingOut.LocalIsoSplitting`, `exists_algEquiv_localizationAway_awayLift_eq` gives such an isomorphism compatible with `e` through the canonical maps `Localization.awayLift`.

`exists_mem_algHom_localizationAway_of_finitePresentation` factors an `R`-algebra map from a finitely presented `S` to a localization `Tₘ` of `T` through `T_t` for one `t ∈ M`: choose denominators for the images of finitely many generators, then a further element of `M` killing the finitely generated ideal of relations (`exists_mem_mul_eq_zero_of_fg`). For the main theorem this factorization is applied in both directions and the principal opens are shrunk until the two maps are mutually inverse; `exists_notMem_comap_isLocalization_away` rewrites a localization of `S'_{g'}` away from one element as a localization of `S'` away from one element. `exists_notMem_algEquiv_localizationAway_awayLift_eq_of_isLocalization_atPrime` is the case of a finitely presented `B`-algebra `A` with `B_p` and `A_Q` the same ring: some `A_a ≅ B_f` with `a ∉ Q`, `f ∉ p`.

The module docstrings name two results that are not in the file, among them a compatible version in the namespace `Algebra.FinitePresentation`; the compatible version is `exists_algEquiv_localizationAway_awayLift_eq` above.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/SpreadingOut/LocalIsomorphism/AwayIsomorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 12 are kept. The 2 left out are not needed by the results for which the extract is made: `Algebra.FinitePresentation.exists_algEquiv_localizationAway_awayLift_eq_of_algEquiv_atPrime`, `Stacks.SpreadingOut.LocalIsoSplitting.exists_notMem_algEquiv_localizationAway_of_isLocalization_atPrime`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
