# Acyclicity after pushing forward an injective scheme module

Module `StacksFrontier.AlgebraicGeometry.RelativeCechAcyclic.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For scheme morphisms j : U → X and f : X → S, `rightAcyclic_pushforward_obj_injective` shows that j_*I is acyclic for f_* when I is an injective module sheaf on U. It uses the corresponding ringed-space result: the underlying sheaf of j_*I is flasque, and such sheaves are acyclic for further direct image. The statement asks only for injectivity of I, without an open-immersion hypothesis on j. It is not a Čech-derived comparison. The module docstring also announces the vanishing of R^q f_*(j_* F) for quasi-coherent F with j and j ≫ f affine, the acyclicity of the relative Čech coefficient factors and the identity j_* ⋙ f_* = (j ≫ f)_*; these results are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 12.2.4 | `rightAcyclic_pushforward_obj_injective` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeCechAcyclic/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeCechAcyclic.isZero_rightDerivedPlus_pushforward_comp`, `Stacks.AlgebraicGeometry.RelativeCechAcyclic.isZero_rightDerived_pushforward_comp`, `Stacks.AlgebraicGeometry.RelativeCechAcyclic.pushforward_comp`, `Stacks.AlgebraicGeometry.RelativeCechAcyclic.relativeCechPresheaf_obj_obj_eq_pushforward`, `Stacks.AlgebraicGeometry.RelativeCechAcyclic.rightAcyclic_pushforward_comp`, `Stacks.AlgebraicGeometry.RelativeCechAcyclic.rightAcyclic_relativeCechFactor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
