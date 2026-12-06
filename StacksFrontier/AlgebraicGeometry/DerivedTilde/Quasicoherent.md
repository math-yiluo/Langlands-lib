# Quasi-coherent modules as a weak Serre class on an affine scheme

Module `StacksFrontier.AlgebraicGeometry.DerivedTilde.Quasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine scheme Spec R, `shortExact_map_moduleSpecΓFunctor` shows that global sections preserve a short exact sequence of module sheaves when its left term is quasi-coherent. Global sections preserve finite limits (`moduleSpecΓFunctor_preservesFiniteLimits`), and in `epi_secF_map_g_of_shortExact` the long exact cohomology sequence and affine vanishing of H¹ of the left term supply surjectivity on the right, transported from abelian groups to R-modules by `epi_moduleSpecΓFunctor_map_of_epi_secF_map`.

If the outer terms of a short exact sequence are quasi-coherent, `isQuasicoherent_X₂_of_shortExact` deduces it for the middle term. Compare the sequence with the one obtained by global sections and then associated sheaf. Both rows are short exact, and the associated-sheaf counit is invertible on the outer terms, so it is invertible on the middle. Together with closure under kernels, the zero object `isQuasicoherent_containsZero` and closure under cokernels, this yields `isQuasicoherent_isWeakSerreClass`, and `isQuasicoherent_isWeakSerre` gives the five-term form: in an exact sequence A₀ → A₁ → A₂ → A₃ → A₄ with the four outer terms quasi-coherent, so is A₂. `derivedQuasicoherent_isTriangulated` gives the resulting triangulated full subcategory of D(𝒪_{Spec R}), for any model of the derived category. Exactness of global sections here is not asserted for arbitrary short exact sequences.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedTilde/Quasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
