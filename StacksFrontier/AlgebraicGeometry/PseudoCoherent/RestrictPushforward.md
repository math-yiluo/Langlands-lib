# Underived pushforward commutes with restriction to an open

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.RestrictPushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism i : Z → X of ringed spaces and an open U of X, set V=i⁻¹(U). `restrictPushforwardIso` gives a natural isomorphism between pushing a module forward along i and restricting to U, and restricting first to V and pushing forward along the restricted morphism.

Each leg is by definition a single pushforward of sheaves of modules. The comparison identifies the two functors on opens (`restrictPushforwardOpensIso`), checks that the two maps of structure sheaves agree under it (`restrictPushforwardData_eq`, by `rfl`), and turns this into the isomorphism with `SheafOfModules.pushforwardCongr₂`. `restrictPushforwardStructureModuleIso` specializes it to the structure module, using that restricting the structure module gives the structure module of the open subspace. These are underived functors.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 III 1.9.2 | `isContinuous_restrictOpensInclusion` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/RestrictPushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
