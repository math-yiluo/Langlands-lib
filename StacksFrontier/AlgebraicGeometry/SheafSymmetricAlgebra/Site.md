# The sectionwise symmetric algebra of a module presheaf

Module `StacksFrontier.AlgebraicGeometry.SheafSymmetricAlgebra.Site`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a presheaf of commutative rings `O` on a category and a presheaf of `O`-modules `F` (ring and modules in one universe), take over each object the symmetric algebra of the module of sections over the ring of sections. A semilinear map of modules induces a semilinear map of the degree-`n` pieces of the symmetric algebras (`gradedMapₛₗ`, with `gradedCongr` for a linear equivalence). Applied to the restriction maps of `F`, whose induced maps compose, this assembles each degree `n : ℤ` into a presheaf of modules (`siteGradedPiece`). The sectionwise products commute with restriction (`siteMul`), and the units are compatible sections (`siteOne`), giving `sitePresheafAlgebra` as graded algebra data.

The multiplication is commutative with the degree identification (`siteMul_comm`, a heterogeneous equality), and the negative pieces are zero (`siteGradedPiece_eq_zero_of_neg`). The construction is sectionwise and does not by itself assert the sheaf condition or use base change along a scheme morphism. The module docstring also announces the degree-one generator and the commutation of its sections, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/Site.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 20 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.SymGraded.genCommutes_siteGen`, `Stacks.SymGraded.gradedMapₛₗ_oneG`, `Stacks.SymGraded.gradedMapₛₗ_symMulₗ`, `Stacks.SymGraded.gradedMapₛₗ_ιG`, `Stacks.SymGraded.siteGen`, `Stacks.SymGraded.siteGen_app_val`, `Stacks.SymGraded.siteGradedPiece_obj`, `Stacks.SymGraded.sitePresheafAlgebra_mul`, `Stacks.SymGraded.sitePresheafAlgebra_one`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
