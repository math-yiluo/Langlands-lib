# Maps into a degreewise product of DG modules

Module `StacksFrontier.Algebra.DifferentialGraded.Module.ProductHomotopy`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let P and Qᵢ be right DG modules over a DG algebra A over a commutative ring R, and let πᵢ : P → Qᵢ be DG maps that separate elements and jointly lift every family of components of one common degree to that degree in P. `DifferentialGradedModule.exists_productLift` lifts additive maps T → Qᵢ respecting both scalar actions and of a common degree c to an additive map T → P with the same properties. On homogeneous pieces it uses the degreewise lift, then it sums finitely many such lifts for a general element of T. Separation (`eq_of_proj_eq`) proves the map laws.

If all Qᵢ are right orthogonal to acyclics, `rightOrthogonal_acyclic_of_product` gives the same for P: assemble the degree −1 null-homotopies of the components, and check their homotopy equation after each projection. The presentation concerns degreewise products, not a product of ungraded underlying modules. The module docstring also lists lifts of families of homomorphisms and of graded homomorphisms; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/ProductHomotopy.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.exists_gradedHomLift`, `DifferentialGradedModule.exists_gradedHomLift_aux`, `DifferentialGradedModule.exists_homLift`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
