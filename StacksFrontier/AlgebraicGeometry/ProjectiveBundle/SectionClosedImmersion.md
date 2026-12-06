# Separatedness of a projective bundle

Module `StacksFrontier.AlgebraicGeometry.ProjectiveBundle.SectionClosedImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent module `ℰ` on any scheme X, `Stacks.SymGraded.isSeparated_projectiveBundleToBase` proves that the structure morphism of `schemeProjectiveBundle` for `ℰ` is separated. It applies the separatedness result for a symmetric algebra with quasi-coherent graded pieces, supplying those pieces' quasi-coherence from quasi-coherence of `ℰ`.

Neither finite type nor local freeness of `ℰ` is required. Despite the module's name, the file proves only separatedness of the projection; it states no closed-immersion result for a section.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01OD](https://stacks.math.columbia.edu/tag/01OD) | `isSeparated_projectiveBundleToBase` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveBundle/SectionClosedImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
