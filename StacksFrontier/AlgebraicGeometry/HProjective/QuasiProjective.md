# Quasi-projectivity of quasi-affine morphisms of finite type

Module `StacksFrontier.AlgebraicGeometry.HProjective.QuasiProjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The predicate `Stacks.HProjective.IsQuasiProjective` requires local finite type, quasi-compactness, and an invertible module on the source that is relatively ample. The projection `IsQuasiProjective.quasiCompact` extracts the quasi-compactness condition.

For `f : X ⟶ S` locally of finite type and quasi-affine in the sense of `StacksIsQuasiAffineHom`, `isQuasiProjective_of_isQuasiAffineHom` proves quasi-projectivity (Stacks Project, Tag 0B3H). Quasi-affineness supplies quasi-compactness, and the inverse image of each affine open is quasi-affine, making the structure sheaf relatively ample. The conclusion is the relative ampleness formulation of quasi-projectivity, not the existence of an immersion into projective space. Part (2) of Tag 087S, the hypothesis it is proved from and the local-finite-type projection, announced in the module docstring, are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B3H](https://stacks.math.columbia.edu/tag/0B3H) | `isQuasiProjective_of_isQuasiAffineHom` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 5.3.4 | `isQuasiProjective_of_isQuasiAffineHom` | (i) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/HProjective/QuasiProjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 3 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.HProjective.IsQuasiProjective.locallyOfFiniteType`, `Stacks.HProjective.ProjectiveCompactification`, `Stacks.HProjective.isHQuasiProjective_of_isQuasiProjective`, `Stacks.HProjective.projectiveCompactification_conclusion_of_isHProjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
