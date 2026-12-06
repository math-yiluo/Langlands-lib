# Stalk maps essentially of finite presentation

Module `StacksFrontier.AlgebraicGeometry.Flatness.EssentialFinitePresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`RingHom.EssentiallyOfFinitePresentation.comp_ringEquiv_source` and `RingHom.essentiallyOfFinitePresentation_respectsIso` give invariance under compatible ring isomorphisms. For f : R → S of finite presentation and a prime q ⊆ S over p = f⁻¹(q), `localRingHom_of_finitePresentation` shows that R_p → S_q is essentially of finite presentation: first base-change the presentation to R_p, then localize at the image of the complement of q. `LocallyOfFinitePresentation.essentiallyOfFinitePresentation_stalkMap` applies this on affine charts to every stalk map of a scheme morphism locally of finite presentation. The conclusion is essentially finite presentation, not finite presentation of the stalk map itself.

The comparison with the single-universe predicate of Tag 00QM (2) that the module docstring lists is not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 1.3.10 | `EssentiallyOfFinitePresentation.localRingHom_of_finitePresentation` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/EssentialFinitePresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `RingHom.EssentiallyOfFinitePresentation.isEssentiallyOfFinitePresentation`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
