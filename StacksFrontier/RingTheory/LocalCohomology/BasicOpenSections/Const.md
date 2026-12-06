# Locally fractional sections and constants

Module `StacksFrontier.RingTheory.LocalCohomology.BasicOpenSections.Const`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a commutative ring and M an A-module, with independent universes; names are in the namespace `Stacks.LocalCohomology`. `moduleSectionsMk M U` is the A-linear map sending m to the locally fractional section m/1 on an open U of Spec A (`moduleSectionsMk_apply` gives its values). `exists_basicOpen_forall_eq_mk` writes any section on U, near a point of U, as a constant fraction m/g on some D(g) ⊆ U: a neighbourhood carrying a fraction m/a is shrunk to some D(b), and then D(ba) with numerator bm works.

`exists_pow_smul_eq_zero_of_forall_mem_basicOpen`: if for every prime 𝔭 ∈ D(g) some element outside 𝔭 kills z, then gⁿ • z = 0 for some n. Every prime containing the annihilator of z then contains g, so g lies in its radical. The module docstring cites Stacks Tags 01HR and 08D0.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/BasicOpenSections/Const.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
