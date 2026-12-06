# Finite field extensions without proper intermediate fields

Module `StacksFrontier.FieldTheory.Separable.NoIntermediateField`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IntermediateField.isSeparable_or_finrank_eq_ringChar_of_forall_eq_bot_or_eq_top`: if L/K is finite and every intermediate field is K or L, then L/K is separable, or `ringChar K` is a prime p, L/K is purely inseparable and [L : K] = p. The first dichotomy comes from the separable closure of K inside L, which is K or L. In the purely inseparable non-separable case, any x ∉ K generates L and has minimal polynomial `X ^ q ^ m - y` (q the exponential characteristic, m ≥ 1). If `x ^ q` were not in K it would also generate L, yet its degree is at most `q ^ (m - 1)`; so `x ^ q ∈ K`, and [L : K] = q, which is then a prime equal to the characteristic.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/FieldTheory/Separable/NoIntermediateField.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
