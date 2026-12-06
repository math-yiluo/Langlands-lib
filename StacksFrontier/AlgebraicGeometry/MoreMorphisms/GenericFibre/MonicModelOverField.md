# A monic polynomial model over the fraction field

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.MonicModelOverField`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a domain with fraction field K, L an essentially finite type, geometrically reduced field extension of K, and K̄ a field extension of K such that L ⊗_K K̄ is a domain. `Algebra.exists_monic_mvPolynomial_model_of_isDomain_tensor` gives v₀, …, vₙ generating L as a field over K and P ∈ A[x₀, …, xₙ], monic in xₙ, whose image over K generates the kernel of evaluation at v. The image of P over K̄ is irreducible. Any K-algebra map from K[x₀, …, xₙ]/(P) to L inducing this evaluation exhibits L as a field of fractions of that quotient.

Choose a separating transcendence basis and a primitive element. Rescaling the latter first by a nonzero polynomial in the basis and then by a nonzero element of A makes it integral over K[x₀, …, xₙ₋₁], with a monic minimal polynomial whose coefficients lie in A[x₀, …, xₙ₋₁]; the rescaled element is the last generator vₙ. Splitting off the last variable identifies the evaluation kernel. The tensor-domain hypothesis gives irreducibility of the base-changed polynomial. The fraction-field assertion here is for the quotient over K, not over A. These are Steps B, C and D(i) of the first proof of Tag 0559.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/MonicModelOverField.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
