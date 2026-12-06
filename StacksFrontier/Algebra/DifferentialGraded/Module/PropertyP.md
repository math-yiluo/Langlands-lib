# Property-(P) resolutions of right DG modules

Module `StacksFrontier.Algebra.DifferentialGraded.Module.PropertyP`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a DG algebra over a commutative ring R, with R, A, all modules and all cell index types in one universe u. `DifferentialGradedModule.directSumShifts` forms direct sums of cohomological shifts of the right regular module, with differential given on each shifted summand by its signed differential. A `PropertyPFiltration` on P (property (P), Tag 09KK) is an increasing sequence of compatibly embedded DG modules Fᵢ ⊆ P whose images exhaust P, whose inclusions have graded retractions, and whose bottom stage F₀ and quotients F_{i+1}/Fᵢ are presented as direct sums of such shifts. `isAdmissibleShortExact_incl_quotientMap` shows that each Fᵢ → F_{i+1} → F_{i+1}/Fᵢ is admissible short exact; the graded section of the projection is built from the graded retraction of the inclusion.

`exists_propertyP_resolution` (Tag 09KP) gives, for every right DG A-module M, a DG map P → M which is a quasi-isomorphism on the underlying cochain complexes, with a property-(P) filtration on P. It transports the resolution `Stacks.DifferentialGraded.DGModule.exists_propertyP_resolution` of the unbundled encoding and its filtration to bundled modules using `bundleFiltration`. The criterion `quasiIso_of_isQuasiIsomorphism` shows that a DG map satisfying `IsQuasiIsomorphism` (every homogeneous cocycle of the target is the image of a cocycle modulo a boundary, and a cocycle of the source whose image is a boundary is a boundary) is a quasi-isomorphism of the underlying cochain complexes; the proof shows that the induced map of cycles modulo boundaries is bijective in every degree.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09KK](https://stacks.math.columbia.edu/tag/09KK) | `PropertyPFiltration` | a filtration as in property (P): exhaustive, admissible inclusions, graded pieces direct sums of shifts A[k]; bundled encoding |
| [09KP](https://stacks.math.columbia.edu/tag/09KP) | `exists_propertyP_resolution` |  |
| [09KK](https://stacks.math.columbia.edu/tag/09KK) | `Stacks.DifferentialGraded.DGModule.PropertyPFiltration` | a filtration as in property (P); unbundled encoding |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/PropertyP.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 58 declarations of the source file 55 are kept. The 3 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.PropertyPFiltration.bottomEquiv`, `DifferentialGradedModule.PropertyPFiltration.quotientEquiv`, `DifferentialGradedModule.forget_map`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
