# Affine sections of an epimorphism of quasi-coherent modules

Module `StacksFrontier.AlgebraicGeometry.SectionEpiAffine.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a scheme, `ψ : M ⟶ N` an epimorphism of quasi-coherent `𝒪_X`-modules and `U` an affine open. Then `Γ(U, ψ)` is an epimorphism (`epi_secF_map_of_isAffineOpen`), that is, `M(U) → N(U)` is surjective (`surjective_app_of_isAffineOpen`). No quasi-compactness of `X` is assumed.

The kernel of `ψ` is quasi-coherent. The proof applies the imported Čech lifting criterion (Tag 01EU) to `0 → ker ψ → M → N → 0`, with the set `standardCovers` of finite standard covers of affine opens: quasi-coherent modules have vanishing higher Čech cohomology for these (`hasVanishingHigherCech_standardCovers`), and every cover of an affine open is refined by one of them (`exists_standardCover_refines`), both read off Tag 01XB. `ofBasisCover` and `toBasisCover` convert between the two cover structures the two inputs use. Surjectivity follows because an epimorphism of abelian groups is surjective.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionEpiAffine/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
