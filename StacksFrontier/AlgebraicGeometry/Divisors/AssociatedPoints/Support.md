# The support of a finite-type module sheaf is closed

Module `StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Support`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The lemma `isClosed_supp` proves that the support of a finite-type module sheaf over a sheaf of rings on a topological space is closed. This is stalkwise support: the points where the stalk is not zero. No scheme structure or quasi-coherence is required.

At a point with zero stalk, choose finitely many generators on an open neighbourhood. Each generator has zero germ and hence restricts to zero on a smaller neighbourhood. Their finitely many neighbourhoods have a common open neighbourhood of the point. The restricted generators still generate stalks there, so every stalk there is zero. Thus the complement of the support is open.

The comparison with the support of a module sheaf on a ringed space, which the module docstring lists, is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01BA](https://stacks.math.columbia.edu/tag/01BA) | `isClosed_supp` |  |
| [056J](https://stacks.math.columbia.edu/tag/056J) | `isClosed_supp` | closed_support |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/Support.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `SheafOfModules.supp_eq_moduleSheaf_supp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
