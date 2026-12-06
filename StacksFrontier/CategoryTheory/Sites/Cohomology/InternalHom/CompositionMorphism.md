# Composition of internal Hom complexes

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.CompositionMorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X : RingedSite.{u, u, u}` and let `K`, `L`, `M` be cochain complexes of `O`-modules; write `SheafHom` for the internal Hom complex. For a degree-`p` section `β` of `SheafHom(L, M)` and a degree-`q` section `γ` of `SheafHom(K, L)` over an object `U`, `compositionCochain` is their composite, a degree-`p + q` cochain from `K` restricted to `U` to `M` restricted to `U`, and `compositionSection` the corresponding section of `SheafHom(K, M)`. Its value on a local section `x` of `K` is `β(γ(x))`, with no extra sign (`compositionSection_apply`, `compositionSection_applyOver`). Composition is `O(U)`-bilinear, compatible with restriction (`compositionSection_restrict`), and satisfies the Leibniz rule `d(β ∘ γ) = dβ ∘ γ + (-1)^p β ∘ dγ` (`compositionCochain_δ`, `compositionSection_d`).

By bilinearity, `compositionTensorMap` is a morphism out of the degreewise tensor product of the underlying presheaves of modules; `compositionPresheafMap` assembles these maps over all bidegrees into a morphism of complexes out of the total complex, the Leibniz rule giving compatibility with the differentials. Its lift through sheafification (`sheafifyLift`) is `compositionMap : Tot(SheafHom(L, M) ⊗ SheafHom(K, L)) ⟶ SheafHom(K, M)`, which sends the pure tensor of `β` and `γ` to their composite (`compositionMap_tensorTotalSection`). `compositionConstruction` (Tag 0A91) bundles this morphism with its formula on homogeneous local pure tensors as a `CompositionConstruction`. A ringed space, seen as the site of its opens, is a special case (Tag 0A8N); no derived replacement is used.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A91](https://stacks.math.columbia.edu/tag/0A91) | `compositionConstruction` |  |
| [0A8N](https://stacks.math.columbia.edu/tag/0A8N) | `compositionConstruction` | the ringed space case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CompositionMorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
