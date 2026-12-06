# The monomial basis of a symmetric power

Module `StacksFrontier.LinearAlgebra.SymmetricPower.MonomialBasis`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an `R`-basis `b` of `M` indexed by `κ` and a finitely supported exponent vector `d` of total degree `n`, `coe_basisSymmetricPower_apply` identifies the basis vector `basisSymmetricPower b n d` of `Symⁿ(M)`, viewed in the symmetric algebra, with `∏ i ∈ d.support, ι(b i) ^ d i`. Apply the polynomial presentation sending `ι(b i)` to `X i`; the right side is the monomial with exponent `d`, and injectivity proves the formula. `coe_symmetricPowerEquivHomogeneousSubmodule_symm_C` identifies the inverse image of a constant `C r` in degree zero with `r • 1`.

The module docstring also announces the formula with the product over all of a finite `κ` and a statement writing each basis vector as a product of `n` degree-one generators; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/LinearAlgebra/SymmetricPower/MonomialBasis.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `SymPow.coe_basisSymmetricPower_apply_eq_prod_univ`, `SymPow.exists_prod_ι_eq_coe_basisSymmetricPower`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
