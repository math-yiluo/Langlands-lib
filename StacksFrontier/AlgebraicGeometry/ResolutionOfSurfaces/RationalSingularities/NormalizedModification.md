# The normalization of a modification over a Nagata domain

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.NormalizedModification`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Spec A be a modification with A a Nagata domain, and suppose quasi-compact opens of X have finitely many irreducible components, as needed to form its normalization. `isModification_normalization_comp`: the composite of its normalization with f is again a modification. The source of f is integral, and X is Nagata because it is locally of finite type over the Nagata base. Its normalization is integral and finite over X, hence proper; normalization is birational, and both properness and birationality compose. This is the normalization step used in Tag 0BG7, not the subsequent cohomology conclusion.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/NormalizedModification.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
