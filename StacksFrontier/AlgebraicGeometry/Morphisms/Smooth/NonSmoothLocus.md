# The non-smooth locus as a closed subscheme

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.NonSmoothLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X ⟶ Y` locally of finite presentation, `AlgebraicGeometry.Scheme.Hom.nonSmoothLocus` is the closed complement of the smooth locus. `nonSmoothSubscheme` gives it the reduced induced structure by using the vanishing ideal sheaf. The map `nonSmoothSubschemeι` is a closed immersion, with range the complement (`range_nonSmoothSubschemeι`).

By the definition of the smooth locus, an `x ∈ X` is in that range exactly when its stalk map is not formally smooth (`mem_range_nonSmoothSubschemeι`). The map `nonSmoothSubschemeToBase` to Y is the inclusion followed by f.

The module docstring also lists a membership criterion for `nonSmoothLocus`, a criterion for the subscheme to be empty and a reducedness instance; the file does not hold them.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 7 VI 4.5 | `nonSmoothLocus` |  |
| EGA | IV 12.1.7 | `isClosed_compl_smoothLocus` |  |
| EGA | IV 6.8.7 | `isClosed_compl_smoothLocus` | more general |
| SGA | 4 XI 2.1 | `isClosed_compl_smoothLocus` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Smooth/NonSmoothLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 11 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Hom.coe_nonSmoothLocus_eq_empty_iff`, `AlgebraicGeometry.Scheme.Hom.isEmpty_nonSmoothSubscheme_iff`, `AlgebraicGeometry.Scheme.Hom.isReduced_nonSmoothSubscheme`, `AlgebraicGeometry.Scheme.Hom.locallyOfFiniteType_nonSmoothSubschemeToBase`, `AlgebraicGeometry.Scheme.Hom.mem_nonSmoothLocus`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
