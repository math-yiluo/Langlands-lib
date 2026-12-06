# Locally trivial and finite locally free of rank one

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Invertible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings `R` on a site, `Stacks.SheafOfModules.Invertible.IsLocallyTrivial M` (a class) means that some family of objects covering the terminal object trivializes `M`: on the slice over each member, the restriction is isomorphic to the structure sheaf as a module. The predicate `IsFiniteLocallyFreeOfRank M r` is a reducible abbreviation for `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank`: local generators that are locally free data, with index types equivalent to `Fin r`.

The theorem `isLocallyTrivial_iff_isFiniteLocallyFreeOfRank_one` identifies the two conditions for `r = 1`. The comparison `freeUniqueIso` identifies the free sheaf on a singleton with the structure sheaf; thus a trivialization provides a one-element basis (`isFiniteLocallyFreeOfRank_one_of_isLocallyTrivial`), and a one-element basis gives a trivialization (`isLocallyTrivial_of_isFiniteLocallyFreeOfRank_one`). The modules are in the universe of the ring. The results use weak abelian-group sheafification and locally bijective weak equivalences on every slice site `J.over X` (on the original site for `freeUniqueIso`).

Separately, `nonempty_linearEquiv_of_module_invertible` shows that an invertible module over a local commutative semiring `A` admits an `A`-linear equivalence with `A`, by Mathlib's result that such an invertible module is free and free invertible modules are isomorphic to the ring.

The sheaf-level comparison is between local triviality and rank-one local freeness, not tensor invertibility. The standalone algebraic statement proves only the direction from invertibility to the linear equivalence. The module docstring also announces that a finite locally free sheaf of rank `r` is locally free and of finite type, that the structure sheaf satisfies both conditions, and the converse over a local ring; none of these is in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 2.4.8 | `nonempty_linearEquiv_of_module_invertible` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/Invertible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 9 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.isFiniteType`, `Stacks.SheafOfModules.Invertible.IsFiniteLocallyFreeOfRank.isLocallyFree`, `Stacks.SheafOfModules.Invertible.isFiniteLocallyFreeOfRank_one_unit`, `Stacks.SheafOfModules.Invertible.isLocallyTrivial_unit`, `Stacks.SheafOfModules.Invertible.module_invertible_iff_nonempty_basis`, `Stacks.SheafOfModules.Invertible.module_invertible_iff_nonempty_linearEquiv`, `Stacks.SheafOfModules.Invertible.module_invertible_of_linearEquiv`, `Stacks.SheafOfModules.Invertible.nonempty_basis_iff_nonempty_linearEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
