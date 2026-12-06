# Finite type descends from a covering family

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalOnCover.Coherence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let M be a sheaf of modules over a sheaf of rings on a site (C,J), and let U be a family with `J.CoversTop U`. If the underlying presheaf of each restriction `M.over (U i)` is of finite type on the corresponding slice site, then the underlying presheaf of M is of finite type (`Stacks.SheafOfModules.isFiniteType_of_over`).

Choose generating families over covers in the slices. The composite family covers the top; the covering sieves in each slice give covering sieves in C on the underlying objects, with the same sectionwise generation equations. The proof indexes the composite family by its range in C. No sheafification is assumed, and the module universe is independent of the ring universe.

The module docstring announces a coherence criterion, but this file proves only finite-type descent, not descent of finite type for the relations.

References: [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN), [Tag 03DL](https://stacks.math.columbia.edu/tag/03DL), [Tag 04IX](https://stacks.math.columbia.edu/tag/04IX).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocalOnCover/Coherence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 4 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
