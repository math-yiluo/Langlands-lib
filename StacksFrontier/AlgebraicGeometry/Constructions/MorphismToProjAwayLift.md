# Ring maps out of a homogeneous localization

Module `StacksFrontier.AlgebraicGeometry.Constructions.MorphismToProjAwayLift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ℕ-graded ring A, a homogeneous `f ∈ A_d`, and a commutative target P, `HomogeneousRatios` consists of additive maps `A_nd → P` intended to evaluate `a/f^n`. They must preserve fraction multiplication, send the unit in degree zero to 1, and send `f/f` to 1. The last condition implies invariance under multiplying a numerator and denominator by the same power of f.

If `d > 0`, `lift` assembles those data into a ring map from the degree-zero homogeneous localization at f, with evaluation formula `lift_mk`. A denominator equal to `f^n` determines the degree nd when powers of f are nonzero; equality of fractions can then be checked after multiplying by powers of f. When a power vanishes, `subsingleton_of_zero_mem` forces the target to be the zero ring, so the ambiguity is harmless.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/MorphismToProjAwayLift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
