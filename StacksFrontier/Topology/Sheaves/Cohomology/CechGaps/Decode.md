# Terms and differentials of Mathlib's Čech complex of a presheaf on a space

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechGaps.Decode`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let (U_i)_{i∈ι} be a family of opens of a topological space X, with ι in the universe u of X, and P a presheaf of abelian groups on X. The file describes Mathlib's Čech complex `(cechComplexFunctor U).obj P` degreewise. For x : Fin n → ι write U_x for the product ∏ᶜ (U ∘ x) in `Opens X`.

- `prodOpens_eq_iInf`: U_x is the intersection ⋂_k U_{x k}; `prodOpens_le`: U_x ⊆ U_{x ∘ f} for every reindexing f.
- `cechDeg U P n` is the family x ↦ P(U_x) over x : Fin (n+1) → ι, whose product is the degree-n term, and `cechCosimp U P` is the cosimplicial abelian group whose alternating coface complex is the Čech complex. `cechCosimp_δ_comp_π`: the x-component of the j-th coface map is restriction from U_{x ∘ δ_j} to U_x, where δ_j is `Fin.succAbove j`.
- `cech_d_eq`: the differential dⁿ is the alternating sum of the coface maps. `cech_d_comp_π` and its form on elements `cech_d_apply`: (dⁿs)_x = ∑_j (−1)ʲ s_{x ∘ δ_j}|_{U_x}.
- `cechEquiv`: an element of degree n is the same as a family of sections s_x ∈ P(U_x); `cechEquiv_symm_apply_π` computes the components of the element built from a family.
- `sum_zsmul_apply`: a finite ℤ-linear combination of homomorphisms of abelian groups is evaluated termwise.

`cechEquiv`, `cechEquiv_symm_apply_π` and `cech_d_apply` take P with values in abelian groups of universe u; `cechCosimp`, `cech_d_eq` and `cech_d_comp_π` allow any universe w of values, given products indexed in universe u.

The module docstring also lists additivity of the Čech complex functor, a description of the degree-n term as a product and of the induced maps; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechGaps/Decode.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 11 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.CechGaps.cechAdditive`, `Stacks.CechGaps.cechEquiv_apply`, `Stacks.CechGaps.cech_X`, `Stacks.CechGaps.cech_map_f`, `Stacks.CechGaps.piMap_add`, `Stacks.CechGaps.piMap_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
