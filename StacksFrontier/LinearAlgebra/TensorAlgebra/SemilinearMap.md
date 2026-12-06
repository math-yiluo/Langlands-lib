# Maps of tensor algebras induced by semilinear maps

Module `StacksFrontier.LinearAlgebra.TensorAlgebra.SemilinearMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For commutative semirings `R, S`, a semiring homomorphism `ϕ : R → S` and a `ϕ`-semilinear `u : M → N`, `TensorAlgebra.mapₛₗ` lifts u to a semiring homomorphism of tensor algebras. Restrict scalars on the target through `ϕ` and apply the tensor-algebra universal property to the resulting linear generator map. `mapₛₗ_ι` and `mapₛₗ_algebraMap` give its values on generators and scalars, and `mapₛₗ_smul` gives semilinearity.

`TensorAlgebra.ringHom_ext` determines maps out by scalars and generators by tensor-algebra induction, yielding the composition and identity formulas. `mapₛₗ_mem_pow_range_ι` respects the n-th powers of the generator submodules by induction on their products and sums. For a target semiring with an R-module structure compatible with multiplication in both factors, `exists_liftRing` and `liftRing` extend a linear generator map using the resulting R-algebra structure. `liftRing_smul` records linearity of the extension.

The module docstring also announces the exterior-algebra analogues, the restrictions of `mapₛₗ` to the degree-n pieces, a spanning description of those pieces and the equations giving the values of `liftRing` on generators and products; they are not in the file. Since `liftRing` is chosen from `exists_liftRing`, the file records only its linearity.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/LinearAlgebra/TensorAlgebra/SemilinearMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 51 declarations of the source file 14 are kept. The 37 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
