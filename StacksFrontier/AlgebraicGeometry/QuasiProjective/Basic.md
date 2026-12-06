# Quasi-projective morphisms

Module `StacksFrontier.AlgebraicGeometry.QuasiProjective.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The predicate `StacksIsQuasiProjective f` for `f : X ⟶ S` means that `f` is locally of finite type and quasi-compact and that `X` admits an invertible module ample relative to `f` in the sense of `Stacks.RelativeAmple.IsRelativelyAmple`. This is the quasi-projectivity clause of Tag 01VW, not the projective-space immersion condition.

`StacksIsQuasiProjective.locallyOfFiniteType` and `StacksIsQuasiProjective.exists_isRelativelyAmple` extract the local finite type condition and the ample invertible module. To introduce the predicate, `StacksIsQuasiProjective.mk'` takes local finite type and a relatively ample invertible module. No separate quasi-compactness premise is required there because it is included in relative ampleness. The module docstring names the declarations by their source names and also announces a quasi-compactness projection and an unfolding lemma, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01VW](https://stacks.math.columbia.edu/tag/01VW) | `StacksIsQuasiProjective` | quasi-projective |
| [01VX](https://stacks.math.columbia.edu/tag/01VX) | `locallyOfFiniteType` | finite_type |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 5.3.1 | `StacksIsQuasiProjective` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiProjective/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.IsQuasiProjective.quasiCompact`, `AlgebraicGeometry.isQuasiProjective_iff`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.IsQuasiProjective` is `AlgebraicGeometry.StacksIsQuasiProjective` here; `AlgebraicGeometry.IsQuasiProjective.exists_isRelativelyAmple` is `AlgebraicGeometry.StacksIsQuasiProjective.exists_isRelativelyAmple` here; `AlgebraicGeometry.IsQuasiProjective.locallyOfFiniteType` is `AlgebraicGeometry.StacksIsQuasiProjective.locallyOfFiniteType` here; `AlgebraicGeometry.IsQuasiProjective.mk'` is `AlgebraicGeometry.StacksIsQuasiProjective.mk'` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
