# Two uniform bounds for an ideal-power system

Module `StacksFrontier.RingTheory.Filtration.IdealPowerSystem`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `I` be an ideal of a commutative ring `R`. A `Stacks.RingTheory.IdealPowerSystem` consists of `R`-modules `M n` with transition maps `M n → M m` for `m ≤ n` that compose, projections to a fixed module `M₀` compatible with them, and multiplication maps `I ^ k ⊗ M n → M (k + n)` that become scalar multiplication on `M₀`; it also requires that a multiple of an element `x ∈ M n` with zero projection dies under the transition map back to degree `k`. A `Subsystem` is a family of submodules closed under the multiplications; it is finitely generated (`Subsystem.FG`) if finitely many homogeneous elements generate it in every degree through `genSubmodule`, and the system is Noetherian (`IsNoetherianSystem`) if every subsystem is.

- `range_proj_le`: if homogeneous generators of degrees at most `c` generate the whole system, then for `r ≥ c` the image of `M r → M₀` lies in `I ^ (r - c) M₀`.
- `ker_proj_eq_ker_tr`: if generators of degrees at most `c` generate the kernels of the projections (`kerSubsystem`), then for `m + c ≤ k` the kernel of `M k → M₀` equals the kernel of `M k → M m`.
- `exists_uniform_bound`: in a Noetherian system one `c` gives both, taking the larger of the generator degrees of `topSubsystem` and `kerSubsystem`.

The module docstring calls this the algebraic core of Stacks Tag 02OA.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Filtration/IdealPowerSystem.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 25 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.RingTheory.IdealPowerSystem.trivialSystem`, `Stacks.RingTheory.IdealPowerSystem.trivialSystem_isNoetherianSystem`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
