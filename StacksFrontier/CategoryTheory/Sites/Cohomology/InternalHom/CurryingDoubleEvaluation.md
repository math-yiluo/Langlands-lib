# Currying on a local pure tensor is double evaluation

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.CurryingDoubleEvaluation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site with weak sheafification of abelian sheaves satisfying `WEqualsLocallyBijective`, a sheaf tensor product additive in each variable and all total tensor complexes, for a degree-`n` section `α` of `SheafHom(K, SheafHom(L, M))` over `U`, `applyHomSectionOver_curryFun_tensorComplexSection` computes its curried section `curryFun X U α` on `k ⊗ l` with `k ∈ K^t(U)` and `l ∈ L^r(U)`. The value is obtained by evaluating `α` at `k` to get a degree-`(t + n)` Hom section and then applying that to `l`, yielding an element of `M^(t+r+n)(U)`; there is no sign. The intermediate degrees are explicit arguments with their equations. The proof rewrites with the defining pure-tensor formula `applyHomSectionOver_curryFun` and with `curryRule_degree`.

The module docstring also announces the same formula over an arbitrary arrow of the site; that variant is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CurryingDoubleEvaluation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.applyHomSectionOver_curryFun_tensorComplexSection_over`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
