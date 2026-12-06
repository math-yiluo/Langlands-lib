# Codimension of a point closure in a scheme

Module `StacksFrontier.AlgebraicGeometry.CodimensionOneDivisor.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`codimension_closureSingleton_eq_coheight` identifies the codimension of the irreducible closed subset given by the closure of a point with the order-theoretic coheight of the point in the specialization order of any scheme.

A scheme is sober and T₀, so taking the closure of a point is an order isomorphism from the specialization order to the irreducible closed subsets. The proof transports coheight across that order isomorphism. No local Noetherianity, unique factorization, or projective-space hypothesis is needed for this topological comparison. The algebraic reduction toward Tag 0BXL and the comparison with Krull dimensions of local rings, which the module docstring announces, are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CodimensionOneDivisor/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 1 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.CodimensionOneDivisor.HasNoEmbeddedPoints`, `Stacks.AlgebraicGeometry.CodimensionOneDivisor.IsEmbeddedPoint`, `Stacks.AlgebraicGeometry.CodimensionOneDivisor.codimension_closureSingleton_eq_one_iff`, `Stacks.AlgebraicGeometry.CodimensionOneDivisor.idealOfClosedSubscheme`, `Stacks.AlgebraicGeometry.CodimensionOneDivisor.isPrincipal_of_codimension_one_of_associatedPrimes_height_eq_one`, `Stacks.AlgebraicGeometry.CodimensionOneDivisor.isPrincipal_of_forall_associatedPrimes_height_eq_one_mvPolynomial`, `Stacks.AlgebraicGeometry.CodimensionOneDivisor.isPrincipal_of_isUnmixed_of_minimalPrimes_height_eq_one`, `Stacks.AlgebraicGeometry.CodimensionOneDivisor.isPrincipal_of_isUnmixed_of_minimalPrimes_height_eq_one_mvPolynomial`, `Stacks.AlgebraicGeometry.CodimensionOneDivisor.ringKrullDim_stalk_eq_codimension_closureSingleton`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
