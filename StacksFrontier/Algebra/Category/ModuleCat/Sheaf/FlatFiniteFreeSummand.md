# Flat finitely presented module sheaves are locally summands of finite free sheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatFiniteFreeSummand`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F be a sheaf of modules over a sheaf O of commutative rings on (C,J). The theorem `Stacks.SheafOfModules.exists_coveringSieve_retract_free_of_presentation` assumes a finite presentation of F on the slice over W and the local finite-matrix relation factorization property of F (`HasLocalFiniteRelationFactorizations`). It gives a covering sieve of W on each arrow V ⟶ W of which `F.over V` is a retract of a finite free sheaf of modules over the slice over V: for some finite type I there are morphisms i from `F.over V` to the free sheaf on I and r back, with `i ≫ r = 𝟙 _`.

Evaluating the presentation matrix and the generators on the terminal object of the slice gives relations among sections of F over W. The criterion factors the restricted generator sections through finitely many new sections by a matrix annihilating the restricted relations. After restriction along V ⟶ W, which preserves finite colimits and the unit sheaf, that matrix defines a map from the free sheaf on the generators to a finite free sheaf. It kills the relations and therefore descends along the presentation cokernel to i. The new sections define r, and their factorization equation shows `i ≫ r = 𝟙 _`.

The theorem `exists_coveringSieve_retract_free` obtains the same conclusion over every object U when F is flat (the library's `Stacks.SheafOfModules.IsFlat`) and locally of finite presentation (Mathlib's `SheafOfModules.IsFinitePresentation`). Flatness supplies the finite-matrix criterion, and the covering by finite presentations and the covering sieves of local retracts are composed using stability under restriction. The theorem uses the common ring and module universe max(v,w), where v is the arrow universe, weak sheafification with the local-bijectivity characterization on the site and all slices, and sheaf compatibility under forgetting commutativity of rings. The result is a local retract statement, not a choice of a basis.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08FD](https://stacks.math.columbia.edu/tag/08FD) | `exists_coveringSieve_retract_free` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatFiniteFreeSummand.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
