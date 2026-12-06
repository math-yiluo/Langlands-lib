# Surjectivity on affine sections of quasi-coherent algebra sheaves

Module `StacksFrontier.AlgebraicGeometry.SectionEpiAffine.AlgebraSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a scheme and `φ : A ⟶ B` a morphism of sheaves of `𝒪_X`-algebras whose underlying morphism of sheaves of commutative rings `φ.right` is locally surjective.

- `epi_underlyingModuleMap_of_isLocallySurjective`: the underlying morphism of `𝒪_X`-modules is an epimorphism. It has the same sections and maps on sections as `φ.right`, so it is locally surjective, and a locally surjective morphism of sheaves of modules is epi.
- `surjective_sections_of_isLocallySurjective`: if moreover `A` and `B` are quasi-coherent and `U` is an affine open, then `A(U) → B(U)` is surjective. This applies the imported surjectivity on affine sections of an epimorphism of quasi-coherent modules to the underlying module map.

Surjectivity is only claimed over affine opens; no quasi-compactness of `X` is assumed. The module docstring also announces quasi-coherence of `𝒪_X` as an algebra and the case of a structure morphism, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionEpiAffine/AlgebraSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SectionEpiAffine.isQuasicoherent_unitAlgebra`, `Stacks.SectionEpiAffine.surjective_structureMap_of_isLocallySurjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
