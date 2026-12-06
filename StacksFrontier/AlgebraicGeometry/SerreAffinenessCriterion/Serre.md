# Affine basic neighborhoods and a unit-ideal criterion

Module `StacksFrontier.AlgebraicGeometry.SerreAffinenessCriterion.Serre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme `X`, `isAffineOpen_basicOpen_of_le` makes the basic open `X_r` of a global section `r` affine if it lies in an affine open `U`, by identifying it with the basic open of `r|_U`. On quasi-compact `X`, `exists_isAffineOpen_basicOpen_mem_of_le` consequently turns such neighbourhoods at all closed points into affine basic neighbourhoods at all points. `exists_finset_isAffineOpen_basicOpen`: a quasi-compact `X` covered by affine basic opens of global sections is covered by finitely many of them.

`isAffine_of_forall_isClosed_singleton_of_span_eq_top` concludes that a quasi-compact `X` is affine when every closed point lies in an affine basic open of a global section and every finite family of global sections with affine basic opens covering `X` generates the unit ideal of `Γ(X, ⊤)`. It applies `AlgebraicGeometry.isAffine_of_isAffineOpen_basicOpen` to the extracted finite cover. Both properties are hypotheses; the vanishing of cohomology they come from is not used.

The module docstring also lists a quasi-affineness result from the first hypothesis alone; it is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 5.1.2 | `exists_isAffineOpen_basicOpen_mem_of_le` | d) ⇒ d') |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SerreAffinenessCriterion/Serre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SerreAffinenessCriterion.iSup_basicOpen_eq_top_of_span_eq_top`, `Stacks.SerreAffinenessCriterion.isQuasiAffine_of_forall_isClosed_singleton`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
