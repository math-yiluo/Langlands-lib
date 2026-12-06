# Element-level calculus of Čech cochains of abelian presheaves

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechElementChase.Cocycle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For presheaves of abelian groups P, Q on a space X and a family (U_i)_{i∈ι} of opens (X, ι and the groups in one universe u), the file states on elements how Mathlib's Čech complex `cechComplexFunctor` behaves. Its degree-n term is the product of the P(U_x) over x : Fin (n+1) → ι, where U_x is the Čech open ∏ᶜ (U ∘ x), the intersection of the U_{x k}.

- `cech_ext`, `cech_eq_zero` and `cech_π_zero`: a cochain is determined by its components, and the zero cochain has zero components.
- `cechMap_π_apply` and `cechMap_d_apply`: the map induced by α : P → Q acts on components by α and commutes with the differentials; `cech_d_d_apply` says d ∘ d = 0 on elements.
- `cechD_zero_apply`: (d⁰t)_x is the difference of the restrictions to U_x of the two components of t at the faces of x. `cechD_zero_eq_zero_of_restrict`: if every component of t is the restriction of one section of P over an open W containing the Čech opens, then d⁰t = 0. `zeroCocycle_agree`: the components of a 0-cocycle agree after restriction to any open contained in two Čech opens.
- `exists_coboundary_of_cocycle`: in an ℕ-indexed cochain complex of abelian groups with zero homology in degree 1, every 1-cocycle is a coboundary.
- `map_homOfLE_comp`, `prodOpens_le_obj` and `obj_le_prodOpens_const`: restriction is transitive, a Čech open lies in each of its members, and U_i lies in the Čech open of the constant 0-simplex at i.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechElementChase/Cocycle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
