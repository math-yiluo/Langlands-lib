# Currying a section on a slice

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.CurryingOnASlice`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a degree-`n` section `α` of `SheafHom(K, SheafHom(L, M))` over `U`, `curryRule` sends sections `k ∈ K^t(W)`, `l ∈ L^r(W)` over `g : W ⟶ U` to the successive evaluation at `k`, then `l`, in `M^d(W)` with `r + (t + n) = d`. Bilinearity (`curryRule_add_left`, `curryRule_smul_left`, `curryRule_add_right`, `curryRule_smul_right`) and compatibility with restriction (`curryRule_restrict`) follow from the corresponding internal-Hom evaluation laws.

`curryTensorMap` extends the rule through the tensor of the two module terms on the slice by its universal property; it assumes weak sheafification of abelian sheaves with `WEqualsLocallyBijective`. `curryComponent` then assembles all bidegrees with `t + r = c` to give the component from degree `c` of the restricted total tensor complex to degree `d = c + n` of `M|_U`; this and the following also assume additivity of the sheaf tensor product in each variable and existence of all total tensor complexes. `curryCochain` packages these as a degree-`n` cochain; `curryCochain_v_section` gives the defining value on each homogeneous local tensor. No closedness of `α` is assumed here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CurryingOnASlice.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
