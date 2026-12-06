# Finite free modules and their retracts on an affine scheme

Module `StacksFrontier.Homology.PseudoCoherentRelative.TildeFiniteFree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`hasFiniteBiproducts_modules`: the modules on a scheme have finite biproducts. On `Spec R`, `tildeFinPi` identifies the sheaf associated to Rⁿ = `Fin n → R` with the n-fold biproduct of R^~, and `finiteFreeIsoTilde` reads this as an isomorphism between the finite free module `StrictlyPerfect.finiteFree` of rank n and (Rⁿ)^~. `exists_finiteProjective_tilde_of_retract_finiteFree` (affine case of Stacks 0BCI): a retract of the finite free module of rank n is N^~ for a finite projective R-module N; it applies the imported retract result through `finiteFreeIsoTilde`. Conversely, `isDirectSummandOfFiniteFree_tilde`: for N finite free, N^~ is a direct summand of a finite free module, via `tildeIsoFinPi` and `retractOxMod`. `isStrictlyPerfect_tildeComplex` (Stacks 08C4 on `Spec R`): the complex associated to a complex of R-modules with finitely many nonzero terms, each finite free, is strictly perfect. The module docstring also announces a version in which N becomes finite free on a finite cover of `Spec R` by standard opens; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherentRelative/TildeFiniteFree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AffineTilde.exists_finite_span_free_away_of_isDirectSummandOfFiniteFree`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
