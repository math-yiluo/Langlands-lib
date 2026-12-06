# Currying of internal Hom complexes on a ringed site

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.CurryingIsomorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For cochain complexes `K`, `L`, `M` of `O`-modules on a ringed site `X`, `sheafHomTensorCurryIso` is the isomorphism of complexes `SheafHom(K, SheafHom(L, M)) ≅ SheafHom(Tot(K ⊗_O L), M)` (Stacks 0A90). It is stated under weak sheafification of abelian sheaves with `WEqualsLocallyBijective`, additivity of the sheaf tensor product in each variable, and `HasMapBifunctorReg` for every pair of complexes, so that the total tensor complexes exist.

Over each object `U`, `curryFun` sends a degree-`n` section `α` to the section whose value on a homogeneous pure tensor `k ⊗ l` is `α(k)(l)`, with no sign (`applyHomSectionOver_curryFun`, via `curryRule`). `uncurryFun` reverses this: fix a homogeneous section `k` of `K` and evaluate the given section at `k ⊗ l`. The intermediate maps `uncurryValue`, `uncurryInnerHom`, `uncurrySection` and `uncurryCochain` assemble these values on the slice over `U`, using bilinearity and compatibility with restriction.

`uncurryFun_curryFun` and `curryFun_uncurryFun` verify inverseness, by extensionality of Hom sections (`homSection_ext`) and on homogeneous pure tensors (`homSection_tensor_ext`). Linearity of `curryFun` and compatibility with restriction, transferred to `uncurryFun` through the bijection, assemble the degreewise maps `curryHom` and `uncurryHom` into `curryIsoX`. `curryCochain_delta` checks that currying commutes with the differentials, where the Koszul signs of the total tensor complex and of the Hom differential cancel by `(-1)^(t+n+1) = (-1)^(n+1)(-1)^t`. The components of `sheafHomTensorCurryIso` are `curryHom` and `uncurryHom` (`sheafHomTensorCurryIso_hom_f`, `sheafHomTensorCurryIso_inv_f`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A90](https://stacks.math.columbia.edu/tag/0A90) | `sheafHomTensorCurryIso` | the currying isomorphism |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CurryingIsomorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 61 declarations of the source file 60 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.uncurryHom_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
