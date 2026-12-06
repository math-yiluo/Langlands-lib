# The annihilator subsheaf of an ideal acting on a module

Module `StacksFrontier.AlgebraicGeometry.QuasiCoherent.Extend.IdealAnnihilator`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An ideal sheaf on a scheme `X` is given as a module `I` with a monomorphism `i : I ⟶ 𝒪_X`. For an `𝒪_X`-module `F`, `annihilatorSubsheaf I F i` is the supremum of the submodules of `F` whose sections over each open `U` are killed by the sections of `I` over `U`. `mem_annihilatorSubsheaf_iff`: a section `s ∈ F(U)` lies in it exactly when, for every open `V ⊆ U`, every section of `I(V)` kills `s|_V`. The latter condition defines a presheaf submodule (`locallyAnnihilatedPresheafSubmodule`), which is a subsheaf (`locallyAnnihilatedSubmodule`) because the condition is local; this subsheaf is one of the submodules in the supremum and contains each of them, as submodules are stable under restriction, so the two agree.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01PP](https://stacks.math.columbia.edu/tag/01PP) | `annihilatorSubsheaf` | the subsheaf of sections annihilated by I |
| [01PO](https://stacks.math.columbia.edu/tag/01PO) | `mem_annihilatorSubsheaf_iff` | the subsheaf |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiCoherent/Extend/IdealAnnihilator.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
