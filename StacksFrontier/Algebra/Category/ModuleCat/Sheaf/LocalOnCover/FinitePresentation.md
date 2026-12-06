# Finite presentation is local on a covering family

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalOnCover.FinitePresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let M be a sheaf of modules over a sheaf of rings R on (C,J). Suppose abelian groups of the module universe admit weak sheafification on each slice and iterated slice, and the morphisms inverted by sheafification there are exactly the locally bijective ones. Then `Stacks.SheafOfModules.isFinitePresentation_iff_exists_cover_isFinitePresentation` says that M has Mathlib's finite-presentation property if and only if some family U, indexed by a type in the universe of the objects of C, covers the top and all restrictions `M.over (U i)` have that property. Modules and rings share one universe.

For the forward direction, a finite global presentation of each `M.over (U i)` from a quasi-coherence datum of M is transported to the slice of the slice site over its terminal object, where it is a quasi-coherence datum on a one-member covering family. Conversely, compose the local covers and transport each finite presentation from the iterated slice to the corresponding single slice. The ambient category C need not have a chosen terminal object: the cover condition is `CoversTop`.

References: [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN) and [Tag 03DL](https://stacks.math.columbia.edu/tag/03DL). The theorem uses Mathlib's predicate `SheafOfModules.IsFinitePresentation`. The module docstring also announces an equivalence with finite global presentations of the restrictions; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocalOnCover/FinitePresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.isFinitePresentation_iff_exists_cover_finite_presentations`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
