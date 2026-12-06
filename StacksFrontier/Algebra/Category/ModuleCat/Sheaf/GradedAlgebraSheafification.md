# Sheafification of an integer-graded algebra

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedAlgebraSheafification`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let α : R₀ ⟶ R be a locally bijective comparison from a ring presheaf to a ring sheaf, on a site with weak sheafification of abelian groups and weak equivalences characterized by local bijectivity. For an integer-graded R₀-algebra A, `sheafify` sheafifies each homogeneous piece. The map `sheafifyMul` extends the original multiplication first in one argument, then the other, and recovers bilinearity over R. The unit is the image of the degree-zero unit. The identities on original sections and `liftSieve_mem` yield the algebra laws: lift the finitely many sections over a common covering sieve, use the original laws there, and apply separatedness.

A degree-one map sheafifies as `sheafifyGen`. If its original images commute pairwise on each object, `pairwiseCommutes_sheafifyGen` gives the same property for the sheafified generator by the local lifting argument. Given a family of degreewise presheaf maps to the underlying scalar-restricted pieces of a target sheaf algebra, preserving the unit and products, `existsUnique_desc` extends it uniquely to a unital graded homomorphism by the sheafification adjunction in every degree.

The site, ring and module universes are independent. The module docstring also announces the action of the sheafification on multiplicative families of morphisms and the transfer of the square-zero condition to the sheafified generator; neither is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraSheafification.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 28 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.GradedAlgebra.sheafifyGradedHom`, `Stacks.GradedAlgebra.sheafifyGradedHom_app`, `Stacks.GradedAlgebra.sheafify_mul`, `Stacks.GradedAlgebra.sheafify_one`, `Stacks.GradedAlgebra.sheafify_piece`, `Stacks.GradedAlgebra.squareZero_sheafifyGen`, `Stacks.exists_lift_of_liftSieve`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
