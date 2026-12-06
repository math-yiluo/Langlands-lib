# The quasi-finite locus of an arbitrary morphism

Module `StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.Locus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme morphism `f : X ⟶ S`, `AlgebraicGeometry.quasiFiniteLocus f` is the interior of the set where f is of finite type and quasi-finite at the point. `mem_quasiFiniteLocus_iff` identifies this interior with the entire set. At a point of the set, choose affine neighbourhoods on which the ring map is of finite type, then take the open locus where the stalk maps are quasi-finite. Restriction to these opens does not change the stalkwise condition.

The map from this open to S is locally of finite type and locally quasi-finite by `locallyOfFiniteType_quasiFiniteLocus` and `locallyQuasiFinite_quasiFiniteLocus`. These use the finite-type charts and invariance of stalkwise quasi-finiteness under open restriction. The ambient map need not be locally of finite type.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01TI](https://stacks.math.columbia.edu/tag/01TI) | `mem_quasiFiniteLocus_iff` | openness of the quasi-finite locus |
| [01TI](https://stacks.math.columbia.edu/tag/01TI) | `locallyOfFiniteType_quasiFiniteLocus` | the induced morphism, local finite type |
| [01TI](https://stacks.math.columbia.edu/tag/01TI) | `locallyQuasiFinite_quasiFiniteLocus` | the induced morphism, fiber isolation |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/QuasiFinite/Locus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
