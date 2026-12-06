# Finite-presentation models and conditional good diagrams

Module `StacksFrontier.AlgebraicGeometry.Limits.GoodDiagramFromStep`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let S = lim Sᵢ be a limit-Noetherian situation indexed by a nonempty directed preorder with affine transition morphisms. For `X′ → S` of finite presentation, `exists_finitePresentationModel_pullbackIso` gives a finite-presentation W → Sᵢ at some stage and an isomorphism X′ ≅ S ×_{Sᵢ} W over S. This is finite-presentation descent in the over-category, transported using pullback symmetry; the index type is in the scheme universe.

For quasi-separated `X → S` of finite type, `nonempty_goodDiagram_of_isOneAffineOpenStep` assumes `IsOneAffineOpenStep` and yields a finite-type W → Sᵢ with a closed immersion X ↪ S ×_{Sᵢ} W over S. The single-affine hypothesis supplies the closed embedding into a finite-presentation scheme over S, which is then descended. `nonempty_goodDiagram_id` needs no such hypothesis: for the identity on S it takes the identity at a stage and uses the pullback projection isomorphism. The realisation of these hypotheses at affine morphisms of finite type, announced in the module docstring, is not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 VIB 10.0 | `exists_finitePresentationModel_pullbackIso` | (ii), special case |
| SGA | 4 VII 5.2 | `exists_finitePresentationModel_pullbackIso` | b: noetherian stages |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/GoodDiagramFromStep.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.LimitNoetherianSituation.nonempty_goodDiagram_of_isOneAffineOpenStep_of_isAffineHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
