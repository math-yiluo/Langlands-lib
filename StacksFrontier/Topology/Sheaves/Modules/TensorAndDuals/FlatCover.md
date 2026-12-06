# Covering a sheaf of modules by extensions by zero of the structure sheaf

Module `StacksFrontier.Topology.Sheaves.Modules.TensorAndDuals.FlatCover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space, 𝒪 a sheaf of rings on X (valued in `RingCat`) and F a sheaf of 𝒪-modules in Mathlib's `SheafOfModules`, all in one universe u. `Stacks.SheafOfModules.exists_epi_from_coproduct_jShriek_unit` proves that there are a type I in universe u, opens U_i of X for i ∈ I, and an epimorphism

∐_{i ∈ I} j_{U_i!}(𝒪|_{U_i}) ⟶ F,

where j_{U!} is `ExtensionByZeroModules.jShriek` and 𝒪|_U is the free module of rank one over `ExtensionByZeroModules.resRing U O`. The attribute gives it as part (1) of Tag 05NI.

The cover is explicit. The index set is the type of pairs (U, s) with s ∈ F(U), and the summand for (U, s) maps to F by the transpose, under j_! ⊣ j^*, of the morphism 𝒪|_U ⟶ F|_U sending 1 to s. A section t of F over U is the image of the section over U of the summand for (U, t) that comes from 1, so the map is locally surjective on the underlying presheaves of abelian groups, hence an epimorphism. The direct sum is the categorical coproduct.

Two local instances supply sheafification of presheaves of abelian groups on the opens of X and the identification of the morphisms it inverts with the locally bijective ones.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05NI](https://stacks.math.columbia.edu/tag/05NI) | `exists_epi_from_coproduct_jShriek_unit` | part (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/TensorAndDuals/FlatCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
