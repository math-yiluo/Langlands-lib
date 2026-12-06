# Cohomology of derived base change on larger subcomplexes

Module `StacksFrontier.Homology.DerivedCategory.SubcomplexEnlargementTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring map `f : A →+* B`, let `E` be degreewise extension of scalars on complexes and `T` any left derived functor of `E ⋙ Q`, with unit `α`. `Stacks.SubcomplexEnlargement.exists_enlargements_stagewise_elementwise` supplies a cardinal `κ`, depending only on `f`, such that: if `b : E M ⟶ N` makes `α.app M ≫ Q.map b` an isomorphism, and monic subcomplexes `M₁ ⟶ M`, `N₁ ⟶ N` carry a compatible `b₁ : E M₁ ⟶ N₁`, there are maps `m₂ : M₂ ⟶ M`, `n₂ : N₂ ⟶ N` of total size at most the maximum of `κ` and the total size of `M₁`, `N₁`.

For any compatible monic subcomplexes `M' ⟶ M`, `N' ⟶ N` containing the degreewise images of `m₂`, `n₂` and receiving `M₁`, `N₁` by `p`, `q`, every class of `Hⁱ(T(Q M₁))` killed by the comparison at `M₁` is killed by `p`, and the image under `q` of each class of `Hⁱ(N₁)` lies in the image of the comparison at `M'`. The proof lifts the enlargement of `exists_enlargements_killing_kernel_and_covering_image` into `M'`, `N'` and transports it by naturality.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/SubcomplexEnlargementTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
