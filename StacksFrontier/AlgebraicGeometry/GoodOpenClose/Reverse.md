# Recovering the ratio locus from twist multiplication

Module `StacksFrontier.AlgebraicGeometry.GoodOpenClose.Reverse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ℕ-graded commutative ring S and d ∈ ℕ, the union of the good opens of Proj S coincides with the ratio locus for d. The reverse inclusion follows from the multiplication map for the twists of degrees d and −d.

- `oneSection` gives the constant section 1 of a twist whose degree is zero. `multEvalHom` evaluates a presheaf tensor at a point after sheafification and twist multiplication. On a pure tensor it multiplies the two values.
- `mem_ratioLocus_of_isIso_mul` assumes the multiplication of the degree d and −d twists is an isomorphism after restriction to an open U. It puts each point of U in the ratio locus.
- `whereInvertible_le_ratioLocus` applies this to the union of opens where the d-divisible twists are invertible and multiply isomorphically. `whereInvertible_eq_ratioLocus` combines the inclusions, and `whereInvertible_eq_iSup_basicOpen_mul` writes the locus as the union of D₊(fg) with degrees e + d and e.

The multiplication isomorphism lifts the section 1. Local surjectivity of the sheafification unit then represents the lift near each point by a finite sum of pure tensors. Evaluating gives a sum of products equal to 1, to which `mem_ratioLocus_of_sum_eq_one` applies. The other inclusion uses `TwistTensor.ratioLocus_le_whereInvertible`.

The reverse argument uses only the multiplication clause of `IsGoodOpen`, at the multiples 1 and −1 of d. The module docstring illustrates the distinction from invertibility alone at the prime (α) of k[α, β], where α has degree 1 and β degree 2. The degree-one part of the graded localization is free of rank one there, and the point lies outside the ratio locus for d = 1.

The file cites Stacks Project Tag 01MU, Tag 01MO, and Tag 01CA.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodOpenClose/Reverse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 16 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.GoodOpenClose.instIsPrimeOfPoint`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
