# Base change of relative ampleness in a Cartesian square

Module `StacksFrontier.AlgebraicGeometry.AmpleBridge.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an isomorphism `i : A ⟶ B`, pullback preserves ampleness of an invertible module (`Stacks.AmpleBridge.isAmple_pullbackModule_of_isIso`). For `q : Y ⟶ S` and an isomorphism `e : X ⟶ Y`, if M is invertible and q-ample, `e^*M` is ample relative to `e ≫ q` (`isRelativelyAmple_comp_of_isIso`). The proof applies the absolute comparison to restrictions over affine base opens and transports the pullback identifications.

`Stacks.AmpleBridge.relativelyAmpleBaseChange` proves that for a Cartesian square of schemes with f : X ⟶ S, f′ : X′ ⟶ S′ and p : X′ ⟶ X, an f-ample module L pulls back to an f′-ample module. The stated base-change condition assumes both `L` and `p^*L` are invertible. Identify the square with the chosen fibre product, apply its relative ampleness theorem, and transport across the isomorphism of sources and the induced module isomorphism. No flatness assumption is imposed.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.6.13 | `relativelyAmpleBaseChange` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleBridge/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AmpleBridge.isRelativelyAmple_pullbackModule_of_isPullback`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
