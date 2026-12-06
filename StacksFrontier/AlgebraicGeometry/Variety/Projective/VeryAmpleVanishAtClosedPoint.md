# A section vanishing at a closed point and avoiding chosen points

Module `StacksFrontier.AlgebraicGeometry.Variety.Projective.VeryAmpleVanishAtClosedPoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let L be relatively very ample and invertible over a scheme locally of finite type and quasi-compact over an algebraically closed field k. By `exists_globalSection_vanishing_at_isClosed`, there is a global section vanishing at a chosen closed point and nonvanishing at any given finite family of other points. Closed points are rational in this setting and k is infinite, so `exists_globalSection_vanishing_at_rationalPoint` applies.

If the space is also Noetherian, `exists_globalSection_vanishing_at_isClosed_nonvanishing_genericPoint` takes as avoided points all generic points of irreducible components except the chosen point itself. There are finitely many components, so this is an instance of the same construction.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Projective/VeryAmpleVanishAtClosedPoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
