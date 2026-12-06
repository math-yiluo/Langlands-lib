# Finite generation of affine sections over an algebra sheaf

Module `StacksFrontier.AlgebraicGeometry.QcohOverAlgebra.AffineSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent algebra sheaf A and a quasi-coherent A-module N, a finite family on an affine open U that generates N locally already spans the sections on U over A(U) (`span_eq_top_of_generatesLocally`). The module structure on sections comes from the algebra sheaf, and its underlying structure-sheaf module is quasi-coherent by restriction of scalars.

The proof checks generation on standard opens. To put an arbitrary section in the span, localize and clear a sufficiently high power of each function defining those opens. The base coefficients that move the section into the span form an ideal (`multiplierIdeal`); the powers of the covering functions generate the unit ideal, so the original section is in the span.

Consequently the section module on that chart is finite. If N is of finite type, local finite generating families and refinement by affine opens give `exists_affineCover_module_finite`, a cover by affine opens with finite section modules over the corresponding algebra section rings.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QcohOverAlgebra/AffineSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.QcohOverAlgebra.base_smul_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
