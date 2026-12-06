# Relative dimension of a smooth zero scheme

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.SmoothDivisorDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let G be smooth of relative dimension `r+1` over a field k, and let t be a global section of an invertible sheaf on G. If t is nonvanishing at every generic point of an irreducible component and `Z(t)` is smooth over k, then `AlgebraicGeometry.GoodNeighbourhood.smoothOfRelativeDimension_zeroScheme` proves that `Z(t)` is smooth of relative dimension r. This computes the dimension; smoothness of the zero scheme is a hypothesis.

`topologicalKrullDim_comap_zeroScheme` gives the dimension r of the restricted zero scheme on an integral open provided the image of its generic point lies outside the support of the zero scheme and the restriction of the zero scheme is nonempty. The pullback is the zero scheme of a nonzero section there; the dimension computation is the divisor dimension result of [Stacks Project, Tag 02RK](https://stacks.math.columbia.edu/tag/02RK). The dimension calculation at each point of the smooth zero scheme uses integral opens in G and in `Z(t)`, then compares topological local dimensions along open immersions.

`isOpenImmersion_subschemeMap_comap_of_isOpenImmersion` identifies the pullback of a closed subscheme to an open as open in the closed subscheme. `closure_singleton_mem_irreducibleComponents_of_isOpenImmersion` identifies the closure of the image of a generic point of an irreducible open with an ambient component.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/SmoothDivisorDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
