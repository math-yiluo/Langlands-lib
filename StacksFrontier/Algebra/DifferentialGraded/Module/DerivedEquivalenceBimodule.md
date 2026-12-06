# A derived equivalence from a DG bimodule

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedEquivalenceBimodule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let N be a DG (A,B)-bimodule over DG algebras over a commutative ring R. Assume [N] is compact in D(B), that Hom([N], X[n]) = 0 for every n implies X = 0 up to isomorphism, and that the action comparison Hᵏ(A) → Hom([N], [N][k]) is bijective for every k. Then `DifferentialGraded.Bimodule.isEquivalence_derivedTensorFunctor` makes − ⊗ᴸ_A N an equivalence D(A) → D(B). Compactness is the library's `StacksIsCompactObject`. The formulation with the second hypothesis as weak generation of D(B) by [N] is `isEquivalence_derivedTensorFunctor_of_isWeakTriangulatedGenerator`; the two forms of that hypothesis are matched by `CategoryTheory.ObjectProperty.isWeakTriangulatedGenerator_singleton_iff_forall_hom_eq_zero`, valid for a single object of any category with zero morphisms and a shift by ℤ.

Compactness and the comparison give full faithfulness. By tensor–Hom adjunction a map [N][n] → X corresponds to a map A[n] → RHom(N,X); thus if RHom(N, X) is zero, X is right orthogonal to the shifts of [N] (`rightOrthogonal_shiftClosure_of_isZero_derivedHom`), and the right adjoint has zero kernel by weak generation. With its exactness this gives essential surjectivity. `derivedTensorEquivalence` uses the adjunction unit and counit to exhibit RHom(N,−) as the quasi-inverse. No R-linearity assertion is made. The module docstring also lists a lemma that weak generation by one object depends only on its isomorphism class; it is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09S7](https://stacks.math.columbia.edu/tag/09S7) | `isEquivalence_derivedTensorFunctor` | the equivalence of triangulated categories, not the R-linearity of the functor |
| [09S7](https://stacks.math.columbia.edu/tag/09S7) | `derivedTensorEquivalence` | the equivalence, with RHom(N, -) as quasi-inverse; not the R-linearity |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedEquivalenceBimodule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `CategoryTheory.ObjectProperty.isWeakTriangulatedGenerator_singleton_of_iso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
