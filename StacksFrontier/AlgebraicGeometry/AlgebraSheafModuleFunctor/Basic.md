# The underlying module of an algebra sheaf

Module `StacksFrontier.AlgebraicGeometry.AlgebraSheafModuleFunctor.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme `X`, `Stacks.RelativeSpec.AlgebraSheaf.underlyingModuleFunctor` sends a sheaf of commutative `𝒪_X`-algebras to its underlying `𝒪_X`-module. For `f : A ⟶ B`, `ringSheafMap` is the underlying ring-sheaf map, and `underlyingModuleMap` takes the same section maps as linear maps. Indeed `f (φ_A r · a) = φ_B r · f a`, since `f` is multiplicative and preserves the structural images of scalars. Compatibility with restrictions is the naturality of the ring-sheaf map; identity and composition are checked on sections.

`isQuasicoherent_of_iso` transports quasi-coherence along an algebra-sheaf isomorphism by applying the underlying module functor and using invariance of module quasi-coherence under isomorphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AlgebraSheafModuleFunctor/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
