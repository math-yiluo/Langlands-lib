# A lower bound for the number of irreducible components of nearby fibres

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.NowhereDenseFibres.ComponentCount`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f be quasi-compact and locally of finite type and let η be a generic point of the whole base. If the fibre at η has n irreducible components, `exists_open_ncard_irreducibleComponents_fiber_ge` proves that every fibre over some nonempty open of the base has at least n irreducible components (Tag 0554). The result supplies `irreducibleComponentsLowerBoundAfterShrinking`.

For each component C of the generic fibre the proof takes `componentClosureSubscheme f η C`, the reduced closed subscheme of the source cut out by the closure of the image of C. `componentClosureSubscheme_support` computes its support, and `componentClosureSubscheme_preimage_support` recovers a closed subset of the generic fibre as the trace of that support. `componentClosure_exists_open_image` shows, by generic flatness after factoring through the reduction of the base, that a reduced closed subscheme meeting the generic fibre meets every fibre over an open neighbourhood of η. Shrinking further, the traces of the n subschemes cover each fibre, and by the nowhere-density result for fibres (Tag 054X) the part of each trace lying in the others is nowhere dense, so each trace has a point outside all the others. The fibres are Noetherian (`fiber_isNoetherian`), so this finite closed cover forces the stated component count. This is a lower bound for ordinary irreducible components, not an equality or a count of geometric components.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0554](https://stacks.math.columbia.edu/tag/0554) | `exists_open_ncard_irreducibleComponents_fiber_ge` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 9.7.1 | `exists_open_ncard_irreducibleComponents_fiber_ge` | irreducible components |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/NowhereDenseFibres/ComponentCount.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
