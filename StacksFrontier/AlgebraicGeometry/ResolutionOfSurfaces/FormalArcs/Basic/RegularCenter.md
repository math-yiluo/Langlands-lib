# Reaching a regular centre along a formal arc

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.FormalArcs.Basic.RegularCenter`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_regular_center` proves Tag 0BG3 for a surjection from a two-dimensional Noetherian local domain to a complete DVR, with regular stalk at the generic image and a supplied compatible sequence of blowups at the closed arc images. Some selected closed centre then has a regular local ring.

If the initial kernel is principal, its generator and a lift of a uniformizer generate the maximal ideal, so stage zero is regular. Otherwise, balanced relations modulo the kernel square are obtained from the regular generic stalk. On the chart selected by the uniformizer lift, the transformed kernel generators are the old generators divided by the chart parameter. Each step removes one common parameter power from the relations. When no power remains, Nakayama gives a principal kernel at the centre, implying regularity. This is existence of a regular centre, not regularity of the entire stage.

The module docstring also announces the elimination of redundant kernel generators and the lifted arcs at each stage of the sequence; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BG3](https://stacks.math.columbia.edu/tag/0BG3) | `exists_regular_center` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/FormalArcs/Basic/RegularCenter.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 36 declarations of the source file 16 are kept. The 20 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
