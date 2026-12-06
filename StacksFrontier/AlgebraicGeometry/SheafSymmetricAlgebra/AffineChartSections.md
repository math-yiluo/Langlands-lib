# Symmetric-power sections over affine opens

Module `StacksFrontier.AlgebraicGeometry.SheafSymmetricAlgebra.AffineChartSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent module E on a scheme X and an affine open V, `bijective_sheafifyUnit_app_of_isAffineOpen` states that the sheafification unit from the nth symmetric power of Γ(V,E) over Γ(X,V) (the sectionwise degree-n piece `siteGradedPiece E.val n`) to the sections over V of its sheafification is bijective, for every integer n.

The affine base-change model of the sectionwise power is compared with the associated sheaf of the module over Γ(X,V) on Spec Γ(X,V): `bijective_toTilde_app_top` and `bijective_toPiece_app_top` give bijectivity of the two comparisons on top sections, hence `bijective_sheafifyUnit_app_baseChange_top`, and, the comparison maps being locally bijective, `bijective_sheafifyUnit_app_restrict_top` for the restriction along the affine chart. Comparing restricted sheafification units proves the result on V. This is a statement over affine opens for a quasi-coherent module, not over arbitrary opens.

The module docstring also lists that bijection packaged as an equivalence; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/AffineChartSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SymGraded.symPieceEquiv`, `Stacks.SymGraded.symPieceEquiv_apply`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
