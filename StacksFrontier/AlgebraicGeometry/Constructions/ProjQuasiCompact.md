# Quasi-compactness of Proj and the irrelevant ideal

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjQuasiCompact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a nonnegatively graded commutative ring S, `compactSpace_iff` says that Proj S is quasi-compact exactly when there is a finite set of positive-degree homogeneous elements whose generated ideal has radical containing the irrelevant ideal. Standard opens of all positive-degree homogeneous elements cover; compactness gives a finite subcover, so its homogeneous ideal has empty zero locus in Proj. Conversely, if the irrelevant ideal is contained in the radical, no projective prime can contain all the chosen elements, so their standard opens cover. Each such standard open is affine and quasi-compact. The covering statement announced by the module docstring, that the standard opens of any such finite set cover Proj, is not in the file; only its pointwise form appears, as a step of the proof.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01MD](https://stacks.math.columbia.edu/tag/01MD) | `compactSpace_iff` | quasi-compactness criterion |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjQuasiCompact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Proj.iSup_basicOpen_eq_top_of_irrelevant_le_radical`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
