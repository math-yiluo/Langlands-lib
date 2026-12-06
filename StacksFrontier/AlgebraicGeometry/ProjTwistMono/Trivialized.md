# Local criteria for isomorphisms of module sheaves

Module `StacksFrontier.AlgebraicGeometry.ProjTwistMono.Trivialized`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

When two module sheaves on a scheme are both trivialized on an open, `θ_app_eq` expresses a morphism between them as multiplication by the scalar that sends the source basis to its image in the target basis. If the target basis lifts locally, this scalar is a unit on a smaller open and the map is bijective on sections there and on every smaller open. Gluing then proves `isIso_of_locallySurjective_of_trivializations`, and local surjectivity of a sheaf epimorphism gives `isIso_of_epi_of_trivializations`.

The file also proves that being an isomorphism is local (`isIso_of_isIso_restrict_locally`) and that restriction along an open immersion preserves epimorphisms (`epi_restrictFunctor_map`). For a scheme morphism it gives the usual identifications of pullbacks of free sheaves and of the unit, and shows how a pullback restricted to an open is trivial when the restricted map factors through a trivializing open of the target (`restrictPullbackIsoUnit`).

The module docstring announces that an epimorphism between invertible module sheaves on a scheme is an isomorphism; that result is not in the file, which proves only the versions with local trivializations.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTwistMono/Trivialized.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 21 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjTwistMono.isIso_of_epi_of_isInvertible`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
