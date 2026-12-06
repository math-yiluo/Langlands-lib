# Convergence for the first filtration of a double complex

Module `StacksFrontier.Algebra.Homology.SpectralSequence.DoubleComplex.Convergence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `K` be a `ℤ × ℤ`-indexed double complex in an abelian category `C`, with total complex `Tot(K)` and finitely many nonzero terms on each antidiagonal. `isDegreewiseFinite_totalFiltration₁` shows that the filtration of `Tot(K)` by the first coordinate is degreewise finite: in each degree its projector is the identity below, and zero above, the first coordinates of the nonzero terms.

`isBounded_and_converges_totalFiltration₁` applies convergence for degreewise finite filtrations. The spectral sequence `E` is supplied, with pages isomorphic to `Z/(D ⊓ Z)`; the subobjects `F`, `Z`, `D`, `FH` are arguments pinned to their formulas. Conclusions: `E₀` has finitely many nonzero terms in each total degree; the filtration of each `Hⁿ(Tot(K))` runs from `⊤` to `⊥`; differentials out of a fixed `(p, q)` vanish for large `r`; modulo `F (p + 1)`, the cocycles and coboundaries of step `p` are the greatest lower and least upper bounds of the cycle and boundary subobjects; and a weak Serre class containing one page contains every `Hⁿ(Tot(K))`.

The module docstring's results on the second filtration are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0132](https://stacks.math.columbia.edu/tag/0132) | `isBounded_and_converges_totalFiltration₁` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/SpectralSequence/DoubleComplex/Convergence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 6 are kept. The 3 left out are not needed by the results for which the extract is made: `HomologicalComplex₂.exists_iso_pages_totalFiltration₂`, `HomologicalComplex₂.isBounded_and_converges_totalFiltration₂`, `HomologicalComplex₂.isDegreewiseFinite_totalFiltration₂`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
