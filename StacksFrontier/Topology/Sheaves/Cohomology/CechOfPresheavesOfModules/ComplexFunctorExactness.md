# Exactness of the Čech complex functor on presheaves of modules

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechOfPresheavesOfModules.ComplexFunctorExactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a presheaf of rings on a topological space X, U an open of X and (U_i)_{i∈ι} a family of opens contained in U. `presheafCechComplexFunctor R U obj le` sends a presheaf of R-modules F to its Čech complex for the family, an ℕ-indexed cochain complex of R(U)-modules whose degree-p term is the product of the F(U_{i₀} ∩ … ∩ U_{iₚ}) (Tag 01EI). `presheafCechComplexFunctor_exact` proves that this functor is exact, that is, it preserves finite limits and finite colimits (Tag 01EJ). The family need not cover U; neither statement uses a covering. The structure `CechOpenCover` bundles an index type, an open U, a family of opens contained in U and the equation ⋃ U_i = U.

The functor is the composite of `sectionsOverFunctor R U`, which restricts F to the opens contained in U and regards each F(V) as an R(U)-module by restriction of scalars along R(U) → R(V), with Mathlib's `cechComplexFunctor` for the family seen in `Over U`. The proof shows that both factors are exact. The first is, at each open, an evaluation followed by a restriction of scalars. For the second, arbitrary products of modules are exact (a private lemma), so evaluation of presheaves on formal coproducts and the alternating coface complex preserve finite limits and finite colimits.

The space lives in a universe u, the rings in r, the index type in w and the modules in max v w.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01EI](https://stacks.math.columbia.edu/tag/01EI) | `presheafCechComplexFunctor` | the family is not required to cover `U`, which neither the functor nor its differentials use |
| [01EJ](https://stacks.math.columbia.edu/tag/01EJ) | `presheafCechComplexFunctor_exact` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechOfPresheavesOfModules/ComplexFunctorExactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 21 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.CechExactFunctor.instHasExactLimitsOfShapeDiscreteModuleCat_stacksFrontier`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
