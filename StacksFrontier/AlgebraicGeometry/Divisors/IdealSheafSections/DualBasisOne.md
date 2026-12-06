# A rank-one dual basis from a single generating section

Module `StacksFrontier.AlgebraicGeometry.Divisors.IdealSheafSections.DualBasisOne`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `𝒪` be a presheaf of commutative rings on a site `(C, J)` whose underlying presheaf of rings is a sheaf, `L` a sheaf of `𝒪`-modules, and `e` a section of `L` over an object `U`. If for every object `V ⟶ U` of the slice site `C/U` the map `c ↦ c • e|_V` from `𝒪(V)` to `L(V)` is bijective, then `e` is a basis of `L|_U` as a free module of rank one. The file builds the corresponding dual-basis data.

## Definitions

- `resAlong`, `resRingAlong`: restriction of sections of `L` and of `𝒪` along a morphism of the site, with the result type fixed; they are semilinear and compatible with composition.
- `smulSectionMap x`: the `𝒪(A)`-linear map `c ↦ c • x` for a section `x` of `L` over `A`.
- `coordOfSmulBijective x h`: when `smulSectionMap x` is bijective, its inverse, a linear equivalence `L(A) ≃ 𝒪(A)`; it satisfies `coordOfSmulBijective x h y • x = y`.
- `dualCoordOfSmulBijective U e h`: the coordinate maps over all of `C/U`, assembled into a section of the dual sheaf `L^∨` over `U`.
- `DualBasisOne.ofSmulBijective U e h`: the `DualBasisOne` structure with basis section `e` and this dual coordinate.

## Results

- `coordOfSmulBijective_naturality`: the coordinate commutes with restriction along morphisms of the slice site.
- `ofSmulBijective_e` and `dualApp_dualCoordOfSmulBijective`: the construction returns `e` and the coordinate maps it was built from.

## Proof

Naturality holds because both sides are the unique factor that writes the restricted section as a multiple of the restricted generator: surjectivity gives the coordinate and injectivity its uniqueness.

## What to watch for

- `DualBasisOne` and the dual sheaf `dualSheaf` are the library's own notions, from another file. The hypothesis is bijectivity over every object of the slice site, not only over `U`.
- The site lives in `Type u` with morphisms in `Type v`; rings and modules take values in universe `max u v`.

## References

Tag 0B8M and Tag 0FNV.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/IdealSheafSections/DualBasisOne.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
