# An unrestricted basic-open condition on power sections

Module `StacksFrontier.AlgebraicGeometry.AmpleQuasiAffinePullback.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module `L` on a scheme `X`, `BasicOpenIsPow X L` is the proposition: for every `n ≥ 1`, every global section `s` of `L^⊗n` and every section `g` of `𝒪_X` over the nonvanishing open `X_s`, there are `m ≥ 1` and a global section `t` of `L^⊗m` whose nonvanishing open is `X.basicOpen g`. The module docstring presents it as a consequence of the surjectivity half of Tag 01PW for the structure sheaf.

`basicOpenIsPowNonvanishing` shows that `BasicOpenIsPow X L` implies the library's condition `Stacks.AmplePullback.BasicOpenIsPowNonvanishing X L`, which asks the same only when `X_s` is affine; the proof forgets the affineness hypothesis. Neither condition is proved here.

The module docstring also announces part (2) of Tag 0892 (ampleness of `f^* M` for quasi-affine `f`, under this condition, and for affine `f` without it) and a lemma on affine basic opens in a quasi-affine open; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleQuasiAffinePullback/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AmpleQuasiAffinePullback.exists_isAffineOpen_basicOpen_of_isQuasiAffine`, `Stacks.AmpleQuasiAffinePullback.isAmple_modulePullback_of_isAffineHom`, `Stacks.AmpleQuasiAffinePullback.isAmple_modulePullback_of_isAmple_modulePullback_tensorPowModule`, `Stacks.AmpleQuasiAffinePullback.isAmple_modulePullback_of_isQuasiAffineHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
