# Reading an affine fibre and its support in prime spectra

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Support.AffineFiber`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For affine source and base, with the algebra structure given by the section-ring map, the scheme-theoretic fibre embeds topologically in the prime spectrum of the source ring (`Scheme.Hom.fiberToSpecΓ`, `Scheme.Hom.isEmbedding_fiberToSpecΓ`). Its image consists of primes contracting to the prime of the chosen base point (`Scheme.Hom.range_fiberToSpecΓ`), so its dimension agrees with that of this subspace (`Scheme.Hom.topologicalKrullDim_fiber_eq`).

For a quasi-coherent finite-type module, the support of its pullback to the fibre is the inverse image of the support of the module of global sections under that embedding (`supp_pullback_fiberι_eq_preimage`, from the affine description of supports and the support of a pullback). It identifies homeomorphically with the primes in the module support lying over the given base prime (`image_supp_pullback_fiberι`, `suppFiberHomeomorph`). `topologicalKrullDimAt_supp_fiber` compares the local dimensions at corresponding points of the two supports; the comparison of global dimensions that the module docstring also lists is not in the file.

Auxiliary statements: `primeIdealOf_top` (the prime of a point given by the affine dictionary is the one read off `X ≅ Spec Γ(X, ⊤)`), `comap_algebraMap_isoSpec_hom` (the prime of a source point contracts to the prime of its image) and `mem_support_sections_iff_mem_supp_top` (Stacks 056I over all of an affine X: a point is in the support of F exactly when its prime is in the support of `Γ(F, ⊤)`). The algebra structure is a hypothesis together with an equation identifying its structure map with `f.appTop`, and primes enter with equations identifying them with the primes of points.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Support/AffineFiber.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 11 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.topologicalKrullDim_supp_fiber`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
