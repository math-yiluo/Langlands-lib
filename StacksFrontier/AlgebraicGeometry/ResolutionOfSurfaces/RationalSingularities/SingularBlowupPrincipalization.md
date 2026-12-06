# Principalizing a base ideal at the singular points of a blowup chain

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.SingularBlowupPrincipalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a two-dimensional Noetherian local normal Nagata domain defining a rational singularity. `exists_singularPointBlowupChain_principal`: for a nonzero ideal J of A, there is a finite chain of blowups at singular closed points, with all stages normal, such that the extension of J is principal in every singular stalk of the last stage.

The proof first obtains a modification on which J becomes principal at every point and a normalized blowup chain dominating it ([Stacks, Tag 0BBT]). The comparison between normalized chains and ordinary blowups at singular points gives matching singular loci, so principality transfers by isomorphisms of their local rings over A. `stalkAlgebraOfSpec_eq_baseRingToStalk` identifies the two spellings of the map from A to a local ring used here. The result does not assert principality at the regular points of the last stage.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/SingularBlowupPrincipalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
