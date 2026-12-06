# Projective resolutions of strictly bounded-above complexes

Module `StacksFrontier.Algebra.Homology.Resolution.ProjectiveResolution.BoundedAbove`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In an abelian category with enough projectives, a cochain complex `K` with zero terms above degree `a` has a projective resolution with the same bound and with epimorphic components. This is `ProjectiveResolutionLemma.exists_epiResolution_of_strictlyLE`, also named `statement3`. Its output uses the structure `ProjectiveResolutionComplex K a`, with a specified bound, projective terms, and a quasi-isomorphism to `K`.

`exists_epiResData` assembles the degreewise data from the descending recursion in the companion module. `epiResData_to_resolution` turns these data into the complex and the resolution map. On cohomology, epimorphy follows from the epimorphisms on cycles. For monomorphy, a cycle that becomes a boundary in `K` is itself a boundary: lift the cycle and a witness for its image being a boundary as a compatible pair through the epimorphism onto the preceding pullback. The proof implements this in the abelian category using pseudoelements.

The bound on `K` is a bound on its terms, not merely on cohomology. A comment in the assembly proof suggests that the data are insufficient for the quasi-isomorphism; the proof uses the cycle and pullback fields of the actual structure to establish it.

The module docstring also announces part (2) of Tag 0646, a bounded-above projective resolution of any complex whose cohomology vanishes in large degrees, together with the truncation step it needs; neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0646](https://stacks.math.columbia.edu/tag/0646) | `statement3` | Part (3). |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 3.1.9 | `exists_epiResolution_of_strictlyLE` | Part 1, special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/Resolution/ProjectiveResolution/BoundedAbove.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `ProjectiveResolutionLemma.exists_strictlyLE_quasiIso`, `ProjectiveResolutionLemma.statement2`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 5 others belong to declarations left out.
