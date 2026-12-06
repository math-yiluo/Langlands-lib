# Very ample sections separating a rational point

Module `StacksFrontier.AlgebraicGeometry.Variety.Projective.VeryAmpleVanishAtPoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_globalSection_vanishing_at_rationalPoint`: for a quasi-compact, locally finite type scheme over an infinite field and a relatively very ample invertible sheaf L, a rational point x (`IsRationalPoint`) can be separated from any finite family of points distinct from x by one global section. It vanishes at x and is nonvanishing at each of the other points.

The proof realizes L as the pullback of the first twisting sheaf under an immersion into the Proj of the graded ring of global sections of a sheaf symmetric algebra over the field. It selects a degree-one element of that algebra by rational-point avoidance, then pulls back the corresponding section. The other points need not be rational. The finite-type hypotheses `LocallyOfFiniteType` and `QuasiCompact` are kept to match the tag but are not used in the proof.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B58](https://stacks.math.columbia.edu/tag/0B58) | `exists_globalSection_vanishing_at_rationalPoint` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Projective/VeryAmpleVanishAtPoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
