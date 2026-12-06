# A monic hypersurface domain with prescribed fraction field

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.IntegralModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a domain with fraction field K, and let L be a field extension of K generated as a field by v₀, …, vₙ. Suppose P ∈ A[x₀, …, xₙ] is monic in the last variable and its image in K[x₀, …, xₙ] generates the kernel of evaluation at v. `MvPolynomial.isDomain_and_isFractionRing_quotient_of_monic` proves that A[x₀, …, xₙ]/(P) is a domain, and that L is a field of fractions of it along any map of the quotient to L whose composite with the projection is evaluation at v. Monicity lets the kernel descend from K to A, which gives injectivity of such a map; `IsFractionRing.of_adjoin_eq_top_of_isFractionRing` (an injective map from a commutative ring B to L whose image contains the image of A and a family generating L over K makes L a field of fractions of B) gives the fraction-field property by clearing denominators from A in polynomial expressions in the generators.

If L is essentially of finite type and geometrically reduced over K and L ⊗_K K̄ is a domain for a field extension K̄ of K, `Algebra.exists_integral_model_of_isDomain_tensor` supplies such v and P, with P also irreducible over K̄, together with the domain and fraction-field conclusions. It combines the monic polynomial model over K with the result above.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/IntegralModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
