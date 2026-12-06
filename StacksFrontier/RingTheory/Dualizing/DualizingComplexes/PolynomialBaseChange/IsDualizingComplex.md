# Polynomial scalar extension preserves dualizing complexes

Module `StacksFrontier.RingTheory.Dualizing.DualizingComplexes.PolynomialBaseChange.IsDualizingComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

- `Dualizing.polynomialBaseChange`: for `K` in the derived category of `ModuleCat.{v} A`, its extension of scalars to `A[X]`, an object of the derived category of `ModuleCat.{max u v} (Polynomial A)`. It lifts the module universe, passes to coefficients `ULift A`, extends scalars along the flat, hence exact, map `C : A' → A'[X]` termwise, and restricts back along `A[X] ≃ A'[X]`.
- `Dualizing.polynomialBaseChange_isDualizingComplex` (Tag 0A7J): if `A` is Noetherian and `K` is a dualizing complex, then `polynomialBaseChange K` is a dualizing complex.

The proof checks the three conditions of a dualizing complex. Finite injective dimension passes through each exact step by `finiteInjectiveDimension_mapDerivedCategory`, extension to `A'[X]` sending injectives to modules of injective dimension at most one. Finitely generated cohomology passes through each step. For the homothety condition, the derived endomorphism object of `K` over `A'` is the tensor unit; derived Hom commutes with the flat base change for a pseudo-coherent, bounded below object, so the same holds over `A'[X]`, and `isIso_canonicalHomothety_of_endomorphism_iso_unit` makes the canonical homothety invertible there. The condition is then transported back along the ring isomorphisms to the homothety quasi-isomorphism required for bounded complexes of injectives over `A[X]`. Derived categories are taken at the standard model.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A7J](https://stacks.math.columbia.edu/tag/0A7J) | `polynomialBaseChange_isDualizingComplex` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DualizingComplexes/PolynomialBaseChange/IsDualizingComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
