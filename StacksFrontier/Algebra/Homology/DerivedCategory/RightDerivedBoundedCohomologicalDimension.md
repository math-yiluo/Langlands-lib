# Unbounded right derived functors in finite cohomological dimension

Module `StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedBoundedCohomologicalDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F : A ⥤ B be additive and left exact between abelian categories with chosen derived categories. Let P be a class of objects of A such that P X holds exactly when the single complex X[0] computes the bounded-below right derived functor (in the sense of `ComputesRightDerived`), and suppose every object of A embeds into an object of P. Given a bounded-below right derived functor RF⁺ : D⁺(A) ⥤ D⁺(B), assume Hⁿ(RF⁺(X[0])) = 0 for every X, for one fixed n ∈ ℕ.

`hasRightDerivedFunctor_of_isZero_rightDerived` gives a right derived functor on all of D(A), and for each complex K a quasi-isomorphism K ⟶ L with every term of L in P. For any right derived functor (RF, α) on D(A), α is invertible at such L. For every E in D(A), the maps Hⁱ(RF(τ≤a E)) ⟶ Hⁱ(RF E) are isomorphisms for i ≤ a, and Hⁱ(RF E) ⟶ Hⁱ(RF(τ≥(b−n+1) E)) are isomorphisms for i ≥ b. A lower bound a of E is a lower bound of RF E, and an upper bound b of E gives the upper bound b+n−1; the two bounds are independent implications.

For n > 0, dimension shifting yields vanishing in every degree at least n and bounds the cohomological dimension of each object by n−1. Acyclic replacements and dimension shifting along the cycles of an exact complex show that F preserves quasi-isomorphisms between complexes with terms in P, by applying F to their mapping cones. The resulting derivability structure gives the unbounded derived functor; the truncation triangles and the bounds on replacements give the cohomology comparisons. If n = 0 the hypotheses instead force F = 0.

Some steps are public in the namespace `StacksDraft.RightDerivedBoundedDimension`. `isTriangulated_of_acyclic_replacements` shows that a right derived functor (RF, α) on D(C), with RF and α compatible with shifts, is triangulated as soon as some class P closed under isomorphisms and binary biproducts gives every complex a quasi-isomorphism into a complex with terms in P and α is invertible at all such complexes. For a functor RF⁺ : D⁺(A) ⥤ D⁺(B) with a transformation α from F on K⁺(A), writing Rⁱ F(X) for Hⁱ(RF⁺(X[0])), `homologyTargetIso` compares two presentations of Rⁱ F(X); `isZero_homology_source_single` says that F(X)[0] has no cohomology outside degree 0, so `isZero_homology_of_isIso_unit` gives Rⁱ F(X) = 0 for i ≠ 0 when the unit is invertible at X[0]; and `isZero_homology_left_of_shortExact` deduces, for RF⁺ triangulated and a short exact sequence, Rⁱ⁺¹ F(X₁) = 0 from Rⁱ⁺¹ F(X₂) = 0 and Rⁱ F(X₃) = 0.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07K7](https://stacks.math.columbia.edu/tag/07K7) | `hasRightDerivedFunctor_of_isZero_rightDerived` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 3.1.9 | `hasRightDerivedFunctor_of_isZero_rightDerived` | (2) right, σ=F-acyclics |
| SGA | 4½ Etat_0 4.2.3.2 | `hasRightDerivedFunctor_of_isZero_rightDerived` | right case: Rf on D(A) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedBoundedCohomologicalDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 55 declarations of the source file 50 are kept. The 5 left out are not needed by the results for which the extract is made: `StacksDraft.RightDerivedBoundedDimension.dimension_le`, `StacksDraft.RightDerivedBoundedDimension.isGE_obj_of_isIso_homology_map_truncLEι`, `StacksDraft.RightDerivedBoundedDimension.isLE_obj_of_isIso_homology_map_truncGEπ`, `StacksDraft.RightDerivedBoundedDimension.isZero_obj_zero_of_isLeftKanExtension`, `StacksDraft.RightDerivedBoundedDimension.preservesZeroMorphisms_of_isRightDerivedFunctor`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
