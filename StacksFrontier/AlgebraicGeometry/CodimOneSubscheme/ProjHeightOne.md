# A degree-one element outside an ideal not containing the irrelevant ideal

Module `StacksFrontier.AlgebraicGeometry.CodimOneSubscheme.ProjHeightOne`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Suppose the degree-one elements of an ℕ-graded ring generate the ring as an algebra over its degree-zero part. For an ideal `p` that does not contain the irrelevant ideal, `exists_mem_degreeOne_notMem` produces a degree-one element outside `p`.

Under the generation hypothesis the irrelevant ideal is spanned by the degree-one elements, so otherwise it would be contained in `p`. Applied to a point of Proj, this gives a standard affine chart defined by a degree-one element. The result does not assert any height or principality property of the ideal: the height statement and Tags 0BXL and 0BXU, which the module docstring announces, are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.1.3 | `exists_mem_degreeOne_notMem` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CodimOneSubscheme/ProjHeightOne.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 1 are kept. The 8 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.ProjectiveSpectrum.Proj.height_eq_one_of_mem_associatedPrimes_idealOfClosedSubscheme`, `AlgebraicGeometry.ProjectiveSpectrum.Proj.idealOfClosedSubscheme_isPrincipal_of_codimension_one`, `AlgebraicGeometry.ProjectiveSpectrum.Proj.map_awayToSection_under_eq_ker`, `AlgebraicGeometry.ProjectiveSpectrum.Proj.projectiveSpace_codimension_closureSingleton_eq_one`, `AlgebraicGeometry.ProjectiveSpectrum.Proj.projectiveSpace_exists_homogeneous_eq_idealOfClosedSubscheme_of_codimension_one`, `AlgebraicGeometry.ProjectiveSpectrum.Proj.projectiveSpace_idealOfClosedSubscheme_isPrincipal_of_codimension_one`, `AlgebraicGeometry.ProjectiveSpectrum.Proj.projectiveSpace_idealOfClosedSubscheme_isPrincipal_of_dimension`, `codimension_eq_one_of_topologicalKrullDim_add_one`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
