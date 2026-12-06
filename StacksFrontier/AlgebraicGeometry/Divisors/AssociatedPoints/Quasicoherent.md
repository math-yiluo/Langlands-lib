# Quasi-coherence of images

Module `StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Quasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : M ⟶ N` of quasi-coherent 𝒪_X-modules on a scheme X, `AlgebraicGeometry.isQuasicoherent_image` proves that its categorical image is quasi-coherent. The abelian image is the kernel of the cokernel projection, so closure under cokernels and kernels applies. The resulting property is transported along `Abelian.imageIsoImage f`. The quasi-coherence of the structure sheaf, which the module docstring lists among the main results, is proved in another file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/Quasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
