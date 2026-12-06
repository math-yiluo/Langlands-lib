# A derived tensor formula for algebraic upper shriek

Module `StacksFrontier.RingTheory.Dualizing.UpperShriek.DerivedTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Dualizing.derivedTensorProductOver f L`, for `f : R →+* A` and `L` in `D(A)`, is derived tensor product over `R` with `L`, as a functor `D(R) ⥤ D(A)`. It is computed at a chain complex representing `L` chosen by `objPreimage`; `Dualizing.derivedTensorRepresentative_congr` shows that complexes with isomorphic classes in `D(A)` give isomorphic functors, through `Dualizing.exists_common_source_for_iso` (two such complexes are targets of quasi-isomorphisms out of a common complex). `Dualizing.derivedTensorUnitEvaluationIso` evaluates the functor at `R` in degree zero and returns the tensor factor; `Dualizing.extendScalarsTensorIsoUnit` and `Dualizing.extendScalarsComplexUnitIso` identify extension of scalars on modules and on the unit complex.

## Main results

Let `p` be a polynomial presentation of `f`, with polynomial algebra `P` and surjection `P → A`, and assume `A` is a perfect `P`-module (for a perfect `f` this is Tag 068Y).

- `Dualizing.PolynomialPresentation.nonempty_derivedHom_iso_canonicalDerivedTensor_presentation`: Tag 0BZE for `P → A`, read at the `objPreimage` representative of `RHom_P(A, P)`; `RHom_P(A, -)` is isomorphic to derived tensor product over `P` with that complex.
- `Dualizing.PolynomialPresentation.upperShriekFunctor_iso_derivedTensorProduct` (Tag 0BZU): `p.upperShriekFunctor ≅ Dualizing.derivedTensorProductOver f (p.upperShriekFunctor.obj R₀)`, where `R₀` is `R` in degree zero, that is `f^!(K) = K ⊗ᴸ_R f^!(R)` naturally in `K`. The proof combines the previous result with the iterated change of rings of Tag 08YU, which cancels the intermediate `- ⊗ᴸ_R P`, moves the shift by the number of variables into the tensor factor, and evaluates the factor at `R` by the unitors.

Both conclusions are `Nonempty`, and both hold at an arbitrary module universe `max v u`.

## Watch for

The module documentation also announces a version of the formula with the isomorphism constructed, and a statement assuming `RingHom.Perfect`; neither is in this file, and the closing section heading about the constructed isomorphism has nothing under it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BZU](https://stacks.math.columbia.edu/tag/0BZU) | `upperShriekFunctor_iso_derivedTensorProduct` | at an arbitrary polynomial presentation and an arbitrary module universe |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/UpperShriek/DerivedTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 15 are kept. The 9 left out are not needed by the results for which the extract is made: `Dualizing.PolynomialPresentation.TensorFormula`, `Dualizing.PolynomialPresentation.TensorFormula.classIso`, `Dualizing.PolynomialPresentation.TensorFormula.ctorIdx`, `Dualizing.PolynomialPresentation.TensorFormula.factor`, `Dualizing.PolynomialPresentation.TensorFormula.iso`, `Dualizing.PolynomialPresentation.TensorFormula.mk`, `Dualizing.PolynomialPresentation.tensorFormulaOfDerivedHomIso`, `Dualizing.PolynomialPresentation.tensorFormulaOfPerfect`, `Dualizing.PolynomialPresentation.upperShriekFunctor_iso_derivedTensorProduct_of_perfect`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
