# The product difference for an inverse sequence

Module `StacksFrontier.Homology.DerivedCategory.InverseSystem.RlimBasic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an inverse system `A : Rlim.InvSystemAb`, a functor `ℕᵒᵖ ⥤ Ab`, the file defines the product `Rlim.product A = ∏ₙ Aₙ`, the shift `Rlim.shift A` whose n-th coordinate is the transition map applied to coordinate n+1, and the difference `Rlim.delta A = 𝟙 - shift`, with components xₙ − fₙ₊₁(xₙ₊₁) (`delta_comp_π`, `delta_eq_lift`). The map `Rlim.limitToProduct A` from the limit into the product, given by the limit projections, is a monomorphism (`limitToProduct_mono`) killed by the difference (`limitToProduct_comp_delta`).

`exists_limit_iso_kernel_delta` identifies the limit with the kernel of `Rlim.delta A`, compatibly with `limitToProduct`, and `limit_kernel_iso` restates this with the limit projections: a point of the kernel has adjacent coordinates compatible, which gives a cone over `A`. The first derived limit `Rlim.firstDerivedLimit A` is defined as the cokernel of `Rlim.delta A`; its comparison with the right derived functor of the limit is not in this file. The module docstring also announces a quotient map onto the cokernel, which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/InverseSystem/RlimBasic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `Rlim.productToFirstDerivedLimit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
