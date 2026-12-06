# Diagonal map of complexes into internal Hom

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DiagonalMorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed site `X` (`RingedSite.{u, u, u}`) and complexes K and L of O-modules, `diagonalMap` is the morphism of complexes K → SheafHom(L,Tot(K⊗L)) of Stacks 0A93. For a homogeneous local section k of K, its image sends a section l of L in the appropriate degree to the pure tensor k⊗l included in the corresponding summand of the total; `diagonalMap_applyHomSection` states this formula. The family is first constructed by linear maps over slices and then assembled using the section description of the internal Hom complex.

The auxiliary formulas treat additivity, scalar action, restriction, degree transport and the signed differential on homogeneous tensors, the Koszul Leibniz rule d(a⊗b) = da⊗b + (−1)ᵗ a⊗db being `tensorTotalSectionAt_d`. The resulting diagonal sections `diagonalHomSection` are compatible with the differential (`diagonalHomSection_d`), which gives the complex map.

The module docstring also announces that the diagonal morphism is natural in K and dinatural in L, and a structure packaging it with its characterisation; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DiagonalMorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 48 declarations of the source file 39 are kept. The 9 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.DiagonalConstruction`, `AlgebraicGeometry.RingedSite.DiagonalConstruction.ctorIdx`, `AlgebraicGeometry.RingedSite.DiagonalConstruction.diagonal`, `AlgebraicGeometry.RingedSite.DiagonalConstruction.diagonal_apply`, `AlgebraicGeometry.RingedSite.DiagonalConstruction.mk`, `AlgebraicGeometry.RingedSite.diagonalConstruction`, `AlgebraicGeometry.RingedSite.diagonalMap_natural`, `AlgebraicGeometry.RingedSite.diagonalSliceMap_app`, `AlgebraicGeometry.RingedSite.tensorTotalSectionAt_XIsoOfEq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
