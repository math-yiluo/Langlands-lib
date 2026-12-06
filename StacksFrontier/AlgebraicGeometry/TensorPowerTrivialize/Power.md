# Powers of tensor sections and their local ratios

Module `StacksFrontier.AlgebraicGeometry.TensorPowerTrivialize.Power`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A global section `u` of the nth nonnegative tensor power of a module `L` has a recursively defined (k + 1)-st power `sectionPow L u k` in degree `powDeg n k`, which `powDeg_eq` identifies with n(k + 1); `sectionPow L u 0` is `u` itself. For invertible `L`, `nonvanishingLocus_sectionPow` and `nonvanishingOpen_sectionPow` show that its nonvanishing locus and open agree with those of `u`. The proof iterates the nonvanishing comparison for products of sections.

`resTop_globalSection_mul` computes the restriction to an open of the global section of a product `s · t` as multiplication by `s`, a morphism of modules, applied to the restriction of `t`. With it, `resTop_sectionPow` shows, again for invertible `L`: if one global section `s` of that degree equals f times another, `u`, on an open, their (k + 1)-st powers differ there by the scalar f^(k + 1). The argument inducts on k, using the linearity of the multiplication morphisms on sections and one commutation of homogeneous products. The module docstring also announces a family of trivializations over one open with these powers as generators, and affine trivializing neighbourhoods for the nonnegative tensor powers; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TensorPowerTrivialize/Power.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 12 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.TensorPowerTrivialize.basis_trivializationPow`, `Stacks.TensorPowerTrivialize.exists_isAffineOpen_trivialization_natTensorPow`, `Stacks.TensorPowerTrivialize.nonvanishingLocus_inter_eq_basicOpen_pow`, `Stacks.TensorPowerTrivialize.resTop_sectionPow_succ`, `Stacks.TensorPowerTrivialize.resTop_sectionPow_trivTop`, `Stacks.TensorPowerTrivialize.sectionPow_succ`, `Stacks.TensorPowerTrivialize.trivializationPow`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
