# Pullback of flat sheaves of modules

Module `StacksFrontier.Topology.Sheaves.Modules.TensorAndDuals.FlatPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a morphism of ringed spaces in `RingedSpace.{u, u}` (carrier and structure sheaf in one universe) and G a sheaf of 𝒪_Y-modules. `Stacks.SheafOfModules.modulePullback_isFlat` proves that if G is flat, then f^*G is flat, where f^* is `RingedSpaceModuleAdjunction.modulePullback f`, the left adjoint of the pushforward of modules.

Flatness is the library's `AlgebraicGeometry.SheafOfModules.IsFlat`: tensoring on the right with the module is an exact functor on sheaves of modules. The proof reduces to stalks on both sides by `isFlat_iff_stalk_flat`, so G_{f(x)} is a flat 𝒪_{Y,f(x)}-module, and uses the 𝒪_{X,x}-linear equivalence (f^*G)_x ≅ 𝒪_{X,x} ⊗_{𝒪_{Y,f(x)}} G_{f(x)} of `exists_modulePullbackStalkLinearEquiv`; a base change of a flat module is flat.

Two local instances supply sheafification of presheaves of abelian groups on the opens of a space and the identification of the morphisms it inverts with the locally bijective ones. The result is Tag 0H97 and, for ringed spaces, SGA 4 V 1.7.1.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0H97](https://stacks.math.columbia.edu/tag/0H97) | `modulePullback_isFlat` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 V 1.7.1 | `modulePullback_isFlat` | ringed spaces |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/TensorAndDuals/FlatPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
