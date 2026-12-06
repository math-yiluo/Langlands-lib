# Torsion in the first cohomology of a modification

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.ModificationATorsion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given `f : X ⟶ Spec A` and `a ∈ A`, `AlgebraicGeometry.zeroSchemeStructureSheaf` is the quotient `Q = 𝒪_X / a𝒪_X` as a sheaf of modules on `X` (the cokernel of multiplication by `a`), and `baseToZeroSchemeSections` is the induced `A`-linear map `A ⟶ Γ(X, Q)`. If `X` is integral and the image of `a` is a nonzero global function, `mono_baseSmulModules_unit` makes multiplication by `a` injective on `𝒪_X`, since the function stays nonzero on nonempty opens.

For a modification of the spectrum of a normal domain and `a ≠ 0`, the global functions of `X` identify with `A`. The short exact sequence `0 ⟶ 𝒪_X ⟶ 𝒪_X ⟶ Q ⟶ 0` gives `exists_connecting_base_firstCohomology`: a connecting map with kernel the image of `A` and image the `a`-torsion `H¹(X, 𝒪_X)[a]`. Thus `nonempty_quotient_baseToZeroSchemeSections_equiv_torsionBy` gives an `A`-linear isomorphism from the corresponding quotient of `Γ(X, Q)` to that torsion submodule, and `length_quotient_baseToZeroSchemeSections_eq` equates their lengths.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AXK](https://stacks.math.columbia.edu/tag/0AXK) | `nonempty_quotient_baseToZeroSchemeSections_equiv_torsionBy` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/ModificationATorsion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
