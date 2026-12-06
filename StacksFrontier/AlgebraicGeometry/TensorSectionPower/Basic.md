# Left-bracketed positive tensor powers of modules and sections

Module `StacksFrontier.AlgebraicGeometry.TensorSectionPower.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module M on a scheme X, `powObj` forms left-bracketed tensor powers, with `powObj M 0 = M` and `powObj M (k + 1) = powObj M k ⊗ M` (`powObj_succ`). If M is invertible, `isInvertibleModule_powObj` gives invertibility of these powers by induction, using closure under tensor product.

For any open `U ⊆ X` and `u ∈ Γ(U, M)`, `secPow` starts with u (`secPow_zero`) and iterates the product of two sections over U given by `Stacks.SectionTensorFormula.tensorSection`, giving an element of `Γ(U, powObj M k)`. Invertibility is not required to define this section. Index k denotes exponent `k + 1`, so the base case is not a section of the monoidal unit.

The module docstring also announces the compatibility of these powers with restriction, the power law for a scalar multiple, the nonvanishing locus of a power and a division lemma for a local generator; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TensorSectionPower/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 5 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.TensorSectionPower.map_secPow`, `Stacks.TensorSectionPower.nonvanishingLocus_secPow`, `Stacks.TensorSectionPower.nonvanishingOpen_secPow`, `Stacks.TensorSectionPower.powObj_zero`, `Stacks.TensorSectionPower.secPow_smul`, `Stacks.TensorSectionPower.secPow_succ`, `Stacks.TensorSectionPower.smul_res_basis_injective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
