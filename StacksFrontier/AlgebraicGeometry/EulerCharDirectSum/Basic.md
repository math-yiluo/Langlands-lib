# Cohomology and Euler characteristic of repeated direct sums

Module `StacksFrontier.AlgebraicGeometry.EulerCharDirectSum.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The definition `Scheme.Modules.biprodPow` takes the biproduct 𝒢^{⊞ n} of n copies of a module 𝒢 on X, by recursion on n, starting from the zero object. A module isomorphic to a zero object is coherent (`SheafOfModules.isCoherent_of_isZero`), a biproduct of coherent modules is coherent (`SheafOfModules.isCoherent_biprod`), and so every power of a coherent module is coherent (`SheafOfModules.isCoherent_biprodPow`). All three use that coherent modules form a weak Serre class.

`Module.finrank_fun_fin` gives `Module.finrank k (Fin n → V) = n * Module.finrank k V` for every vector space V over a field k, with no finiteness hypothesis: when V is infinite-dimensional and n is positive both sides are zero.

Fix a field k (in the universe of X) and a morphism f : X ⟶ Spec k. For any two modules 𝒜, ℬ, `nonempty_cohomologyOverField_biprod_linearEquiv` gives a k-linear isomorphism Hᵐ(X, 𝒜 ⊞ ℬ) ≃ Hᵐ(X, 𝒜) × Hᵐ(X, ℬ), with no hypothesis on f or on the modules. The proof does not use additivity of the derived functor: it applies the long exact sequence of cohomology to the split short exact sequence `biprodShortComplex` 0 ⟶ 𝒜 ⟶ 𝒜 ⊞ ℬ ⟶ ℬ ⟶ 0 (splitting `biprodShortComplexSplitting`), uses functoriality to turn `biprod.fst` into a retraction and `biprod.inr` into a section in cohomology, and splits the resulting exact sequence of vector spaces. Induction on n then gives `nonempty_cohomologyOverField_biprodPow_linearEquiv`: Hᵐ(X, 𝒢^{⊞ n}) ≃ (Fin n → Hᵐ(X, 𝒢)), and with `Module.finrank_fun_fin`, `finrank_cohomologyOverField_biprodPow` says that the dimension of Hᵐ(X, 𝒢^{⊞ n}) is n times that of Hᵐ(X, 𝒢).

For f proper, 𝒢 coherent and a proof that 𝒢^{⊞ n} is coherent, `eulerCharacteristic_biprodPow` gives χ(X, 𝒢^{⊞ n}) = n · χ(X, 𝒢), comparing the two alternating sums degree by degree; no finite dimensionality of the cohomology is assumed. Finally, `exists_eulerCharacteristic_eq_mul_of_iso_biprodPow` shows that a module T isomorphic to 𝒢^{⊞ n}, for f proper and 𝒢 coherent, is coherent and has Euler characteristic n · χ(X, 𝒢).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/EulerCharDirectSum/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
