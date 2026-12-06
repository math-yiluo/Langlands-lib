# Comparison and Mayer–Vietoris for abelian sheaf cohomology

Module `StacksFrontier.AlgebraicGeometry.Cohomology.UniformVanishing.SheafComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Scheme.Modules.toAbelianSheaf` forgets the module structure of a module `F` on a scheme `X`. Assuming `HasExt.{u}` for abelian sheaves on `X`, for an open `U` and `n : ℕ`, `hgroupIsoSheafCohomology` identifies `Hgroup X.ringCatSheaf U (n + 1) F`, the right derived functor of sections over `U` computed in `X.Modules`, with `Sheaf.H' F.toAbelianSheaf (n + 1) U`, the Ext-theoretic cohomology of the underlying abelian sheaf. It combines the comparison of Tag 03FD (`sectionsComparisonIso`) with the corepresentation of sections over `U` by the free abelian sheaf on `U`; it is only for positive degree.

For a topological space with abelian sheafification, `isZero_freeYonedaSheaf_bot` shows that the free abelian sheaf on the empty open is zero, since sections over the empty open form a zero group. With `HasExt`, `isZero_sheafCohomology_bot` deduces vanishing over the empty open in every degree, using Hom in degree zero and projectivity in positive degrees. `isZero_sheafCohomology_sup` (Tag 01EB) uses the Mayer–Vietoris exact sequence to show that `Hⁿ⁺¹(U ⊔ V, G) = 0` if `Hⁿ⁺¹(U, G)` and `Hⁿ⁺¹(V, G)` vanish and `Hⁿ(U ⊓ V, G) = 0`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/UniformVanishing/SheafComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
