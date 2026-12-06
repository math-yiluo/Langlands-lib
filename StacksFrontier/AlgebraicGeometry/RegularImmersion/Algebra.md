# Regularity of relative quasi-regular sequences at primes

Module `StacksFrontier.AlgebraicGeometry.RegularImmersion.Algebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R → S` be flat and of finite presentation, let `f₁, …, f_r ∈ S` be a quasi-regular sequence such that `S/(f₁, …, f_r)` is flat over `R`, and let `Q` be a prime of `S` containing every `fᵢ`.

- `isRegular_localization_and_flat_quotients`: the image of the sequence in `S_Q` is a regular sequence, and every partial quotient `S_Q/(f₁, …, f_i)` is flat over `R`.
- `isRegular_fibre`, the step it rests on, in a general form: for a local `R`-algebra `T` that is flat over `S` and essentially of finite type over `R`, and a local homomorphism to `T` from a localization `P` of `R`, the image of the sequence (assumed in the maximal ideal of `T`) is regular in the fibre `T/𝔪_P T`.

For `isRegular_fibre`, quasi-regularity passes by base change to the residue field of `P` (using flatness of the quotient) and by flat maps to the fibre, which is Noetherian and local, where quasi-regular sequences in the maximal ideal are regular. The main theorem takes `P = R_p` with `p = Q ∩ R` and `T = S_Q`, and lifts regularity and flatness of the partial quotients from the fibre along the flat local map `R_p → S_Q`, which is essentially of finite presentation.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RegularImmersion/Algebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
