# Property (I) implies right orthogonality to acyclics

Module `StacksFrontier.Algebra.DifferentialGraded.Module.RightOrthogonalAcyclic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a DG algebra over a commutative ring R, with R, A, its modules and the index types below in one universe. A product of shifts of the character dual of the regular module, `productDualShifts A k`, is formed as the graded character dual of a direct sum of oppositely shifted copies of the algebra. The projections restrict a character to a summand. They are jointly injective, and a family of homogeneous characters of the required degrees assembles to a character in the matching homogeneous degree, giving degreewise joint surjectivity. These properties let the product orthogonality argument apply, since each shifted character dual is right orthogonal to acyclic objects; this gives `DifferentialGradedModule.rightOrthogonal_acyclic_productDualShifts`: such a product lies in the right orthogonal of `acyclic'` in K(A).

`DifferentialGradedModule.rightOrthogonal_acyclic_of_propertyI` then uses the complete-filtration argument to pass right orthogonality from those products, the successive quotients, to the module itself. The hypothesis is a supplied `PropertyIFiltration`, and the conclusion is vanishing of maps from acyclic objects in the homotopy category.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09KS](https://stacks.math.columbia.edu/tag/09KS) | `rightOrthogonal_acyclic_of_propertyI` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/RightOrthogonalAcyclic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
