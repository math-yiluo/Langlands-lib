# Finiteness of modules and their associated sheaves

Module `StacksFrontier.AlgebraicGeometry.Modules.TildeFiniteness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R` and an `R`-module `M`, `AlgebraicGeometry.tilde_isFiniteType_iff` identifies finite type of the associated sheaf `M̃` on `Spec R` with finite generation of `M`. A finite standard-open refinement of local generators gives finite generation of the corresponding module localizations, which implies finite generation of `M`; in the other direction, module generators give global sheaf generators.

`AlgebraicGeometry.tilde_isFinitePresentation_iff` likewise identifies finite presentation of `M̃` with finite presentation of `M`. Given a finite free surjection onto `M`, finite presentation of `M̃` makes the kernel of the associated sheaf map finite type. Exactness for the associated-sheaf functor identifies that kernel with the sheaf of the module kernel, so the finite-type criterion supplies finitely many relations. Conversely, a finite presentation of `M` gives a finite global presentation of `M̃` (by `presentationTilde`), which makes `M̃` of finite presentation; `AlgebraicGeometry.tilde_has_finite_presentation` states the existence of that finite global presentation on its own.

`AlgebraicGeometry.finitePresentation_sections_of_affine` applies the equivalence to an arbitrary finitely presented **quasi-coherent** module sheaf on `Spec R`, via its isomorphism with the sheaf of its global sections: those global sections form a finitely presented `R`-module.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01PB](https://stacks.math.columbia.edu/tag/01PB) | `tilde_isFiniteType_iff` |  |
| [01PC](https://stacks.math.columbia.edu/tag/01PC) | `tilde_isFinitePresentation_iff` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 1.4.5 | `tilde_isFiniteType_iff` | affine base, B = O_Y |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/TildeFiniteness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
