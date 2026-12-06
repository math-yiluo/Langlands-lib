# An invertible module sheaf is exactly one with a tensor inverse

Module `StacksFrontier.AlgebraicGeometry.Ample.DescentStep`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `𝒪` be a sheaf of commutative rings on a site with the required weak sheafification of abelian-group presheaves and the locally bijective description of its equivalences. The tensor of module sheaves is the sheafification of their presheaf tensor. A module sheaf `L` is invertible precisely when there is a module sheaf `N` and an isomorphism `L ⊗ N ≅ 𝒪` (`isInvertible_iff_exists_tensor_iso_unit`, the tensor-inverse characterization of [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)).

If tensoring by `L` is an equivalence, choose a preimage of the tensor unit. Conversely, the given tensor isomorphism, associativity and symmetry give the two composite functors with tensoring by `N` as identity functors up to isomorphism. The unit comparison uses that sheafifying the presheaf of a sheaf returns that sheaf. Invertibility is invariant under isomorphism; no identification of a tensor inverse with the dual is needed. The associativity comparison of tensor functors that the module docstring lists among the main results is imported from another file, not proved here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B8K](https://stacks.math.columbia.edu/tag/0B8K) | `isInvertible_iff_exists_tensor_iso_unit` | tensor_inverse_characterization |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Ample/DescentStep.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 7 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.Invertible.tensorSheafifyLeftIso`, `Stacks.SheafOfModules.Invertible.tensorSheafifyRightIso`, `Stacks.SheafOfModules.Invertible.unitToForget`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
