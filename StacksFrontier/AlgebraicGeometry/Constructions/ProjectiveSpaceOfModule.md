# Projective space of a module

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceOfModule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring k and a k-module V, `AlgebraicGeometry.projectiveSpaceOfModule` is `Proj (Sym_kV)` for the grading by symmetric degree, whose degree-n component is `SymPow.symmetricPower n k V`. When k and V are in the same universe, `projectiveSpaceOfModuleToSpec` gives its structure map to `Spec k`: take the canonical map to the spectrum of the degree-zero part and compose with the spectrum of the algebra map from k. The `Over` instance uses this map. No freeness or finite rank of V is assumed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjectiveSpaceOfModule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
