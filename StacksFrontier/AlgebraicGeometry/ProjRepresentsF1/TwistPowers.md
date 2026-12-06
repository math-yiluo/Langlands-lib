# Multiplication of twists on a Proj generated in degree one

Module `StacksFrontier.AlgebraicGeometry.ProjRepresentsF1.TwistPowers`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a nonnegatively graded commutative ring generated in degree one over A₀. `isIso_twistMultiplicationMap_of_adjoin` proves that the canonical map 𝒪(n) ⊗ 𝒪(m) → 𝒪(n+m) is an isomorphism on Proj A for all integers n and m. Generation implies that the degree-one ratio locus is all of Proj, so the comparison on that locus is global.

`iSup_basicOpen_degreeOne_eq_top` also proves that the standard opens of all degree-one elements cover Proj, by the affine chart cover theorem for a positive-degree generating set. These concern absolute Proj, not a classification of pairs on a scheme mapping to relative Proj. The module docstring also announces results on tensor powers of invertible sheaves and the reduction of the comparison of Tag 01O4 from isomorphism to epimorphism; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjRepresentsF1/TwistPowers.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 2 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjRepresentsF1.isInvertibleModule_tensorPiece`, `Stacks.AlgebraicGeometry.ProjRepresentsF1.isInvertible_tensorPiece`, `Stacks.AlgebraicGeometry.ProjRepresentsF1.isInvertible_tensorPowerNat`, `Stacks.AlgebraicGeometry.ProjRepresentsF1.isIso_pairTwistComparison_app_of_epi`, `Stacks.AlgebraicGeometry.ProjRepresentsF1.twistsAreTensorPowers_iff_epi`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
