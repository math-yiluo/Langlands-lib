# Higher direct image functors for the projective Koszul complex

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.KoszulTopDegree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For projective space of positive dimension n over a scheme S, `push` denotes the q-th right derived functor of module pushforward along the structure morphism, with q a natural number. The composite functor `pullPush` first pulls back a module sheaf from the integral model of projective space and then applies `push`. These definitions let the higher direct image functors act on terms written as pullbacks from the integral Koszul complex. The module docstring announces the vanishing of these functors on the terms of the Koszul complex outside degree n and the exactness of the resulting complex of degree-n higher direct images; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceHigherDirectImage/KoszulTopDegree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.acyclic_push_koszulOver`, `Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.isZero_push_koszulOver_X`, `Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.isZero_push_twistOver_of_neg`, `Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.mono_push_zero_map`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
