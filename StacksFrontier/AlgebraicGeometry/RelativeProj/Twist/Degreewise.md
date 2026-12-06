# Clearing two homogeneous denominators with one exponent

Module `StacksFrontier.AlgebraicGeometry.RelativeProj.Twist.Degreewise`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `φ : 𝒜 →+*ᵍ ℬ` be a graded ring map of ℕ-graded rings that is a degreewise localization away from `g ∈ 𝒜 0` (`IsAwayDegreewise φ g`). For homogeneous `m ∈ ℬ d` and `s ∈ ℬ e`, `Stacks.GradedLocalization.IsAwayDegreewise.exists_common_pow_mul_eq_map` produces `m' ∈ 𝒜 d`, `s' ∈ 𝒜 e` and a single exponent `i` with `φ m' = φ g ^ i * m` and `φ s' = φ g ^ i * s`. Degreewise surjectivity gives separate exponents; a private lemma multiplies each lift by the remaining power of `g`, which keeps its degree, so that both exponents become their maximum. The module docstring also announces a lift of a single homogeneous element with an exponent at least a prescribed bound; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProj/Twist/Degreewise.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.GradedLocalization.IsAwayDegreewise.exists_pow_mul_eq_map_of_mem`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
