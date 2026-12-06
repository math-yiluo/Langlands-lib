# Dimension bounds for fibre supports in flattening

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.FibreSupportDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The quantity on which the induction of Tag 0815 runs is a natural number n with dim Supp(F_s) < n for every s, where F_s is the pullback of F to the scheme-theoretic fibre over s.

- `AlgebraicGeometry.exists_topologicalKrullDim_supp_fiber_lt`: for f : X → S locally of finite type and quasi-compact, with S quasi-compact, and any module F on X, such an n exists. It is a bound for the dimensions of the fibres (imported) plus one, since the support is a subspace of the fibre.
- `AlgebraicGeometry.isFlatOverAt_of_notMem_supp`: F is flat over S at every point outside its support, the stalk there being zero.
- `AlgebraicGeometry.ElementaryDevissage.dimension_lt`: for an elementary dévissage D of F at x, if the support of the fibre module through x has dimension < n, then the relative dimension D.n is < n, because D.n is the local dimension of that support at x.
- `AlgebraicGeometry.genericPoint_mem_open_of_surjective_on_base`: if every fibre of f is irreducible and an open V of X surjects onto S, then V contains the generic point of every fibre.
- `AlgebraicGeometry.topologicalKrullDim_supp_fiber_lt_of_disjoint_surjective_open`: with irreducible fibres of dimension ≤ n, F of finite type and its support disjoint from such an open V, every fibre support has dimension < n, as a proper closed subset of an irreducible finite-dimensional fibre missing its generic point.
- `AlgebraicGeometry.topologicalKrullDim_supp_cokernel_fiber_lt`: the same bound for the cokernel of α : G → F, F of finite type, when the pullback of α to V is an isomorphism; the cokernel's pullback to V is zero, so its support misses V (`disjoint_supp_of_isZero_pullback_open`).

The base case of the induction (flatness when every fibre support is empty), announced in the module docstring, is not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 5.1.4 | `exists_topologicalKrullDim_supp_fiber_lt` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FibreSupportDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isFlatOver_of_topologicalKrullDim_supp_fiber_lt_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
