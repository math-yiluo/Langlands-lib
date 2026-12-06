# Normalizing the fibre product of a resolution and a finite base extension

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.CompleteCaseStepNormalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let B → A be an injective map of domains and Y → Spec B a birational map from an integral scheme. The generic point of Spec A, with function field K, maps to Y via the isomorphism between the function fields of Y and Spec B (`genericPointToResolution`). Together with the generic-point map to Spec A this gives a map `liftToFibreProduct` from Spec K to the fibre product. Its relative normalization X, with the maps `toBase` to Spec A and `toResolution` to Y, is normal (`isNormal_normalization`, from `isNormal_normalization_of_isField`), and X → Spec A is birational (`isBirational_toBase`, via `isBirational_of_surjective_functionFieldMap`).

When A is a Noetherian local ring, precomplete for its maximal ideal, and Y → Spec B is locally of finite type, the fibre product is Nagata. The relative normalization in Spec K is then finite over the fibre product (`isFinite_fromNormalization`, Tag 0AVK), using the residue-field finiteness condition for this generic-point map. For proper Y → Spec B, this gives a modification X → Spec A (`isModification_toBase`). If A is finite over B, the projection of the fibre product to Y is finite, so X → Y is finite as well (`isFinite_toResolution`).

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 2.4.2 | `bijective_functionFieldMap_fromSpecStalk_genericPoint` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/CompleteCaseStepNormalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
