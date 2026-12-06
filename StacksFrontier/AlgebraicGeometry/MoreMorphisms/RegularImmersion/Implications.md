# Regular immersions are Koszul-regular

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Implications`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a regular sequence of sections on an open of a ringed space, `isKoszulSequenceExactOn_of_isRegularSequenceOn` gives exactness of the Koszul complex in positive degrees. On each stalk the germs are weakly regular, hence Koszul-regular. Applying the result to local generators gives `isKoszulRegularIdealSheaf_of_isRegularIdealSheaf`. For an immersion, apply it to the defining ideal of the closed factor to obtain `isKoszulRegularImmersion_of_isRegularImmersion`. No converse is asserted. The module docstring also announces the further implications to `H₁`-regularity and quasi-regularity, and the implications of Tag 063C for the sheaf Koszul complex; they are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [063E](https://stacks.math.columbia.edu/tag/063E) | `isKoszulRegularIdealSheaf_of_isRegularIdealSheaf` | regular implies Koszul-regular |
| [063K](https://stacks.math.columbia.edu/tag/063K) | `isKoszulRegularImmersion_of_isRegularImmersion` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularImmersion/Implications.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 4 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RegularIdealSheaf.germSequence_eq`, `Stacks.AlgebraicGeometry.RegularIdealSheaf.isH1RegularImmersion_of_isKoszulRegularImmersion`, `Stacks.AlgebraicGeometry.RegularIdealSheaf.isIso_quasiRegularMap_of_isH1RegularSequence`, `Stacks.AlgebraicGeometry.RegularIdealSheaf.isIso_quasiRegularMap_of_isKoszulSequenceExactOn`, `Stacks.AlgebraicGeometry.RegularIdealSheaf.isKoszulRegularSequence_of_isRegularSequenceOn`, `Stacks.AlgebraicGeometry.RegularIdealSheaf.isKoszulRegularSequence_of_regularSequence`, `Stacks.AlgebraicGeometry.RegularIdealSheaf.isQuasiRegularIdealSheaf_of_isH1RegularIdealSheaf`, `Stacks.AlgebraicGeometry.RegularIdealSheaf.isQuasiRegularImmersion_of_isH1RegularImmersion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
