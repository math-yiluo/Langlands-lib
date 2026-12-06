# Equality and zero tests in homogeneous localization

Module `StacksFrontier.RingTheory.HomogeneousLocalization.AwayDirectLimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a graded commutative ring with grading indexed by an additive commutative monoid with decidable equality, and a homogeneous of degree d. In `HomogeneousLocalization.Away`, `pow_mul_mem` sends a numerator of degree nd to degree `(n + k)d` by multiplication by `a^k`.

Fractions `x/a^n` and `y/a^m` are equal precisely if `a^(k + m)x = a^(k + n)y` for some `k ≥ 0` (`mk_eq_mk_iff`), and `x/a^n = 0` precisely when a power of a kills x (`mk_eq_zero_iff`). These follow from equality in the ordinary localization. For `n ≤ m`, the fraction can be written as `a^(m − n)x/a^m` (`mk_eq_mk_of_le`). The tests do not assume that a is a non-zero-divisor.

The module docstring also announces the description of `Away 𝒜 a` as a direct limit and the common-denominator result; the file does not contain them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/HomogeneousLocalization/AwayDirectLimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 4 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
