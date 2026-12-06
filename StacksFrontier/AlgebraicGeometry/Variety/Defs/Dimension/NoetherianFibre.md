# Residue-field extensions of locally finite-type morphisms

Module `StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NoetherianFibre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a locally finite-type morphism `g : Y′ → Y` and `y′ ∈ Y′`, `AlgebraicGeometry.residueField_essFiniteType_of_locallyOfFiniteType` gives `Algebra.EssFiniteType` for `κ(g(y′)) → κ(y′)`, with algebra structure induced by the residue-field map of g. The stalk map is essentially of finite type, and the ring-theoretic result for residue-field maps gives the claim. This is essential finite type, or finite generation as a field extension, not a claim of finite generation as an algebra. The module docstring also announces the identification of a base-changed fibre and the local Noetherianity of fibres after base change; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Defs/Dimension/NoetherianFibre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.fiberPullbackIso`, `AlgebraicGeometry.isLocallyNoetherian_fiber_pullback`, `AlgebraicGeometry.isLocallyNoetherian_pullback_of_essFiniteType`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
