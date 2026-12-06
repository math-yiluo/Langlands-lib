# Degreewise products of right differential graded modules

Module `StacksFrontier.Algebra.DifferentialGraded.Module.Product`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a family f of right DG modules over a DG algebra A over a commutative ring R, `productPiece` in degree n is the product of the degree-n submodules of the factors. The carrier `productSubmodule` is the sum of these degree pieces, so a tuple may involve only finitely many different degrees globally even if there are infinitely many factors. The proof of independence reduces to the graded decompositions in each factor. The coordinatewise right action and differential give the DG module `DifferentialGradedModule.product`.

The DG maps `product.π` are its coordinate projections. They jointly determine a point (`product.eq_of_π_eq`), detect degree (`product.mem_grading_iff`), and realize every tuple of components of a common degree (`product.exists_mem_grading`). A family of additive maps taking each degree of its source to a common degree across all factors assembles into tuples in the carrier (`pi_mem_productSubmodule`).

The index type of `product` lies in the universe u of the carriers. For an index type in `Type` (such as ℕ), `uliftProduct` takes the product over `ULift.{u}` of it while keeping projections and the elementwise grading statements indexed by the original type. The module docstring also announces the lift of a family of maps, the categorical universal property and the identification with the categorical product; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/Product.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 42 declarations of the source file 28 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
