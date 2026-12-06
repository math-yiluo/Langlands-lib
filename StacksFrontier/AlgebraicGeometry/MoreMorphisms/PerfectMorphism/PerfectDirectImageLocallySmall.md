# Perfect proper direct image in the locally small derived category

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.PerfectMorphism.PerfectDirectImageLocallySmall`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X → S perfect and proper with S Noetherian, `Stacks.AlgebraicGeometry.PerfectProperDirectImage.isPerfect_derivedPushforward_of_isPerfect_locallySmall` shows that Rf_* preserves perfect objects in the locally small derived-category models. `Stacks.Cohomology.PerfectComplexes.isPerfect_Q_transfer` transports perfectness of a complex between derived models: the same perfect representative and transferred isomorphism witness the property. Choose a representative K of the input and a K-injective resolution K → I. The object Rf_* of K is represented by f_*I in both models, so the standard-model perfect direct-image theorem gives perfectness in the locally small model.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 IV 3.3.2 | `isPerfect_derivedPushforward_of_isPerfect_locallySmall` | 3.3.2.3, special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/PerfectDirectImageLocallySmall.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
