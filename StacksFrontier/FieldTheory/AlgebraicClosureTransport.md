# Relative algebraic closedness transported by field isomorphisms

Module `StacksFrontier.FieldTheory.AlgebraicClosureTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If two field extensions are related by a ring isomorphism of their base fields and one of their top fields making the algebra-map square commute, `IsAlgClosedIn.of_ringEquiv_square` transports relative algebraic closedness from the first extension to the second. The top-field isomorphism transports algebraicity after identifying the scalar structures by the base-field isomorphism. The original relative algebraic closedness then forces the transported elements into the image of the new base field. No common scalar field for all four fields is required.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/FieldTheory/AlgebraicClosureTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
