# Exact affine direct image on quasi-coherent modules

Module `StacksFrontier.AlgebraicGeometry.Duality.AffinePushforwardQcohExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme morphism h : T → S, the instance `preservesFiniteLimits_pushforward` gives left exactness of h_*, which is right adjoint to pullback. For affine h, `epi_pushforward_map` shows that h_* carries epimorphisms between quasi-coherent modules to epimorphisms. On affine opens of S the inverse images are affine, an epimorphism of quasi-coherent modules is surjective on sections over an affine open, and this gives local surjectivity of the image morphism.

For affine h and a morphism g of quasi-coherent modules, `preservesColimit_parallelPair_zero` shows that h_* preserves the cokernel of g. The proof factors g through its image, which is quasi-coherent; by left exactness h_* of the image inclusion is a kernel of h_* of the cokernel projection, which is an epimorphism, so it is a cokernel of that kernel, and h_* of the epimorphism onto the image is again an epimorphism. `preservesColimit_parallelPair` applies this to the difference u − v of parallel arrows, and `preservesColimit_walkingParallelPair` gives the statement for any diagram of shape `WalkingParallelPair` with quasi-coherent objects. The right-exactness statements require affine h and quasi-coherent objects, not arbitrary module sheaves.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/AffinePushforwardQcohExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
