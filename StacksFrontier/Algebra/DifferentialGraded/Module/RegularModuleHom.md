# Shifted regular modules are left orthogonal to acyclics

Module `StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a DG algebra over a commutative ring R, with R, A and its modules in one universe. For a right differential graded module N over A, a map g from a shift A[k] of the regular module is right multiplication by the image of 1. This image is a cocycle in degree −k. If N is acyclic, `exists_d_eq_of_acyclic` gives a homogeneous primitive y in degree −k−1 by exactness of the underlying cochain complex. Right multiplication by y, a ↦ ya, is then an explicit null-homotopy of g (`homotopic_zero_of_acyclic`); the Leibniz sign cancels the sign in the shifted differential.

Consequently every morphism of K(A) from the image of A[k] into an acyclic object is zero (`isZero_hom_toHomotopyCategory_shift_regularModule`), and `leftOrthogonal_acyclic_toHomotopyCategory_shift_regularModule` states this as membership in the left orthogonal of `acyclic'`. Both take the shift among DG modules before passing to the homotopy category. The module docstring also lists the same two statements with the shift taken in K(A); they are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09K1](https://stacks.math.columbia.edu/tag/09K1) | `isZero_hom_toHomotopyCategory_shift_regularModule` | vanishing of the homotopy classes |
| [09K1](https://stacks.math.columbia.edu/tag/09K1) | `leftOrthogonal_acyclic_toHomotopyCategory_shift_regularModule` | left orthogonality of the shifted regular module |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/RegularModuleHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.isZero_hom_shift_regularModule`, `DifferentialGradedModule.leftOrthogonal_shift_regularModule`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
