# The universal property of sectionwise and sheafified symmetric algebras

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricAlgebraConstruction.UniversalProperty`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring presheaf, let F be a module presheaf and A an integer-graded presheaf algebra; suppose `gen : F → A₁` has pairwise commuting images on each object. The construction `unitalHomInt` extends it to a unital graded map from the sectionwise symmetric algebra. On each site object, `cmpSectionsInt` lifts a degree-n section by the ordinary algebra lift and projects it to degree n; the lift is already homogeneous of degree n (`incl_cmpSectionsInt`), which makes the comparison multiplicative, and naturality under restrictions gives the presheaf map. The theorem `existsUnique_unitalHom_symPowInt` states that `unitalHomInt` is the unique unital homomorphism extending `gen`; uniqueness is checked on products of generators in nonnegative degree and holds by vanishing in negative degree.

For a locally bijective comparison from the ring presheaf to a ring sheaf, assuming weak sheafification of abelian groups with locally bijective weak equivalences, `isSymmetricAlgebra_symmetricAlgebraSheafify` transfers the universal property to the sheafified symmetric algebra. The transfer applies the sectionwise universal property after restricting scalars along the ring comparison.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricAlgebraConstruction/UniversalProperty.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 13 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.GradedAlgebra.cmpSectionsInt_apply`, `Stacks.GradedAlgebra.cmpSectionsInt_natCast`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
