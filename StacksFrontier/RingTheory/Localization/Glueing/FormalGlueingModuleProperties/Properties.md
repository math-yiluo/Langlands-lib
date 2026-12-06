# Module properties, tensor products, and algebras under formal glueing

Module `StacksFrontier.RingTheory.Localization.Glueing.FormalGlueingModuleProperties.Properties`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file has one public result, `FormalGlueing.formalGlueing_preserves_moduleProperties_tensor_and_algebras` (Stacks 05EU), a conjunction of three statements.

1. Let `S` be a flat `R`-algebra and `f : Fin r → R` a family such that `R/(f) → S/(f)S` is bijective. There are tensor structures (`LargeModuleMonoidalStructure`) on the module categories over `R`, `S` and every `R_{fᵢ}`, a symmetric monoidal structure on the category of module glueing data, and an equivalence `e` from `R`-modules to glueing data, with `e.functor` the canonical functor and `e.inverse` the sections functor, such that the generic and local projections and both functors of `e` are braided and `e` is monoidal. An `R`-module `M` is finite, finitely presented, flat or projective if and only if its generic module and all its local modules are. Finally `e.mapCommMon` is an equivalence on commutative monoid objects.
2. The same for one element `f` and the categorical pullback of Stacks 05ES: the comparison isomorphism is the one sending `1 ⊗ (1 ⊗ m)` to `1 ⊗ (1 ⊗ m)`, it is monoidal, the four extension-of-scalars functors, the two projections of the pullback and the canonical functor are braided.
3. The same for finitely generated modules over a Noetherian `R`, the `(f)`-adic completion and `R_f`, as in Stacks 05ET.

All structures are asserted to exist. In the proof, the monoidal structure on glueing data or on the pullback is transported along the equivalence of the formal glueing theorem; the projections are braided because their composites with the canonical functor are isomorphic to extension of scalars, which is braided; and the four properties are detected through faithful flatness of `S × ∏ᵢ R_{fᵢ}` (file `MonoidalStructure`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05EU](https://stacks.math.columbia.edu/tag/05EU) | `formalGlueing_preserves_moduleProperties_tensor_and_algebras` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingModuleProperties/Properties.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
