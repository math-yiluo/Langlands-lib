# Residue field isomorphisms and the case-I chart quotient

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.BlowUpResidueField`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isIso_residueFieldMap_iff_surjective` detects isomorphisms of residue fields of a scheme morphism by surjectivity, since a field homomorphism is injective. `isIso_residueFieldMap_of_surjective_stalkMap_residue` tests surjectivity after composing the stalk map with the target residue map.

`bijective_algebraMap_of_rank_le_one` identifies a nontrivial algebra of rank at most one over a field k with k: 1 is nonzero and spans. In particular, `bijective_algebraMap_quotient_of_not_isScalarSqLinear` applies to k[y₂, y₃]/I for a proper ideal I containing the dehomogenized relation in its square, provided the upper-triangular ternary quadratic form has a nonzero coefficient and is not a scalar times a linear square. The case-I colength bound gives rank at most one. The chart-square membership is assumed here, not deduced from singularity of a blowup point. The module docstring also announces the surjectivity test on sections over an open containing the image point, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/BlowUpResidueField.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isIso_residueFieldMap_of_surjective_germ_residue`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
