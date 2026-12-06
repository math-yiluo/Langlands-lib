# Derived coextension as tensoring with a dg bimodule

Module `StacksFrontier.RingTheory.Dualizing.DerivedHomPerfectTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R → A` be a map of commutative rings (one universe) with `A` perfect as an `R`-module. The derived categories of `R`- and `A`-modules are read as derived categories of the differential graded algebras `R` and `A` in degree zero, through `degreeZeroDerivedEquivalence`; `Dualizing.derivedTensorBimoduleFunctor M` is `K ↦ K ⊗_R^𝐋 M : D(R) ⥤ D(A)` for a dg `(R, A)`-bimodule `M`.

- `Dualizing.exists_derivedHom_iso_derivedTensor` (Stacks Tag 0BZE): there is a dg `(R, A)`-bimodule `M` with `RHom(A, −) ≅ − ⊗_R^𝐋 M` (`RHom(A, −)` being `Dualizing.derivedHom (algebraMap R A)`), and the right `A`-module of `M` is isomorphic in `D(A)` to `RHom(A, R)`.
- `Dualizing.DGAResolution.derivedHomIsoDerivedTensor`: for a dg resolution `E` of `A` over `R` whose resolving bimodule is compact in `D(R)` and whose graded dual computes `RHom(E, R)`, the isomorphism holds with `M = Dualizing.DGAResolution.derivedHomTensorFactor`, the bimodule `N ⊗_E A` built from the graded dual `N` of `E`; `derivedHomTensorFactorIso` identifies its class with `RHom(A, R)`, using `baseRegularSingleIso` and `baseRegularPreimageIso` for `R` in degree zero.

The existence theorem takes a Tate resolution of `A` over `R`; perfectness of `A` makes its resolving bimodule compact, and freeness of its homogeneous pieces gives the graded-dual hypothesis. The isomorphism itself factors `RHom(A, −)` through `D(E, d)` (`derivedEquivalence_functor`), rewrites the factor as tensoring with `N`, and composes the two derived tensor products.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BZE](https://stacks.math.columbia.edu/tag/0BZE) | `exists_derivedHom_iso_derivedTensor` | the functor R Hom(A, -) is derived tensoring over R with a differential graded (R, A)-bimodule whose class in D(A) is R Hom(A, R), read through the degree-zero equivalences |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DerivedHomPerfectTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
