# `extra-modules.tsv`

This page holds the table `extra-modules.tsv` as it is, in the code block below. To use it, save the content of the block under that name.

```text
# Modules kept without a kept declaration, because the kept text of other modules uses a name that an
# `export` command of theirs makes, found by compiling: module<TAB>why. tools/stx-extract.py keeps them.
StacksFrontier.RingTheory.LocalCohomology.Deps.PuncturedSpectrumAffine	its `export Stacks (puncturedSpectrum)` in the namespace Stacks.Divisors makes the name Stacks.Divisors.puncturedSpectrum, which the kept text of StacksFrontier.AlgebraicGeometry.Normalization.ComplementSpecialFiber and StacksFrontier.AlgebraicGeometry.Blowup.AdmissibleCompletionDescent uses
```
