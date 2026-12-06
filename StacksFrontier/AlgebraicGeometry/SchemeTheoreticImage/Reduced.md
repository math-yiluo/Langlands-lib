# Scheme-theoretic images of reduced schemes

Module `StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Reduced`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X → Y with X reduced, the scheme-theoretic image is the reduced closed subscheme on the topological closure of the image. The kernel ideal sheaf is the direct image of the zero ideal. On a reduced scheme the zero ideal is the vanishing ideal of the whole space; its image is the vanishing ideal of the closure of the range. This is `ker_eq_vanishingIdeal_closure_range` (Tag 056B), and the instance `isReduced_image` says that the resulting scheme-theoretic image is reduced. No quasi-compactness of f is assumed. The module docstring also announces that the image is supported on the closure of the set-theoretic image; that statement is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [056B](https://stacks.math.columbia.edu/tag/056B) | `ker_eq_vanishingIdeal_closure_range` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 9.5.4 | `ker_eq_vanishingIdeal_closure_range` | partial |
| EGA | I 9.5.9 | `isReduced_image` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SchemeTheoreticImage/Reduced.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Hom.support_ker_eq_closure_range`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
