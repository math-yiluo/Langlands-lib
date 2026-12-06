# Closed immersions of finite presentation

Module `StacksFrontier.AlgebraicGeometry.ClosedImmersionFinitePresentation.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed immersion f : X → Y, `locallyOfFinitePresentation_iff_fg_ker` characterizes local finite presentation by finite generation of the kernel ideal `f.ker.ideal U` on every affine open U of Y. It identifies f with the immersion of its kernel ideal subscheme and transfers the ideal-sheaf criterion across the isomorphism to its image. `finitePresentation_iff_fg_ker` gives the same criterion for finite presentation because a closed immersion is already quasi-compact and quasi-separated. Finite type of the ideal sheaf is read ideal by ideal on affine opens; its equivalence with finite type as a sheaf of modules is not proved here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01TV](https://stacks.math.columbia.edu/tag/01TV) | `finitePresentation_iff_fg_ker` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 1.4.5 | `finitePresentation_iff_fg_ker` | closed immersion case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedImmersionFinitePresentation/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
