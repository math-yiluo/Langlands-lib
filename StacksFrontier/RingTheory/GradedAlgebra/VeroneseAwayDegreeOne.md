# Common-denominator identities for homogeneous fractions

Module `StacksFrontier.RingTheory.GradedAlgebra.VeroneseAwayDegreeOne`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `B` be a commutative ring with an `ℕ`-grading `ℬ` and `b ∈ ℬ e`. In the degree-zero localization `B₍b₎ = HomogeneousLocalization.Away ℬ b`, consider fractions `u / bⁿ` with `u ∈ ℬ (n • e)`. `Stacks.Veronese.awayMk_congr` shows that two such fractions with equal numerators are equal, whatever their degree witnesses. `Stacks.Veronese.awayMk_zero` proves `0 / bⁿ = 0`, and `Stacks.Veronese.awayMk_add` proves `u / bⁿ + v / bⁿ = (u + v) / bⁿ`. The last two follow by comparing values in the ordinary localization `B[1/b]`. The degree `e` is arbitrary.

The module docstring announces an isomorphism between the degree-zero localization at `a` and that of the Veronese subring, and the maps building it; none of these is in the file. Reference: Stacks [01M4](https://stacks.math.columbia.edu/tag/01M4).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GradedAlgebra/VeroneseAwayDegreeOne.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 3 are kept. The 25 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 8 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
