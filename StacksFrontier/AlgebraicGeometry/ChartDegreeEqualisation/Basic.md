# Putting chart ratios in a single degree

Module `StacksFrontier.AlgebraicGeometry.ChartDegreeEqualisation.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `L` be an ample invertible module on a scheme `X`. Take finitely many homogeneous elements `a i` of one positive degree `d` of the graded section ring `Γ_*(X, L)` (Tag 01CV), and finitely many functions `g i j` on each nonvanishing open `X_{a i}`. All results are in `Stacks.ChartDegreeEqualisation`.

`powSec_powSec` and `mul_powSec_powSec` give `(a^N)^m = a^(N m)` and `a^r · a^k = a^(r+k)` up to transport between equal degrees, read back from the section ring by `eq_of_of_eq` and `of_comp_powCongr`. `resTop_ratio_mul` multiplies a relation `t|_U = g · σ|_U` through by a homogeneous element. With these, `exists_ratio_powSec_of_le` raises a relation `t|_U = g · a^k|_U` to any exponent `e ≥ k` by multiplying both sections by `a^(e−k)`; this step does not use ampleness. `exists_ratio_powSec'` writes each function on `X_a` as a numerator over a single power `a^k`, `k ≥ 1`. Finiteness then gives `exists_common_exponent_ratio`: one exponent `e ≥ 1` and numerators `t i j` of degree `d e` with `g i j = t i j / (a i)^e` on `X_{a i}`; `exists_common_exponent_ratio_tensorPow` restates this with global sections of one `tensorPowModule X L N`, the denominators having nonvanishing open `X_{a i}`.

`ratio_eq_of_resTop_eq` shows that such a relation identifies `g` with the coordinate ratio `s k / s i` of a family of sections. If the charts `X_{a i}` cover `X`, `exists_family_ratio_eq` collects denominators and numerators into one family of global sections of `L^⊗N`, indexed by `ι ⊕ (Σ i, κ i)` and generating every stalk, whose coordinate ratios recover the `g i j` on the original charts. This is the equalisation step in the proof of [Tag 01VS](https://stacks.math.columbia.edu/tag/01VS); the immersion itself is not constructed here.

The module docstring also announces the identification of `ratio_eq_of_resTop_eq` read on the chart as a scheme; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ChartDegreeEqualisation/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.ChartDegreeEqualisation.chartRatio_eq_of_resTop_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
