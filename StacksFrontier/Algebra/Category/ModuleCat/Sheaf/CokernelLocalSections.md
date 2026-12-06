# Local sections of a cokernel of sheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CokernelLocalSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of rings on a topological space `X`, and write `π` for the cokernel projection of a morphism `φ : N ⟶ M` of sheaves of `R`-modules. For a section of the cokernel over an open set `V` and a point `x ∈ V`, `Stacks.SheafOfModules.exists_cokernel_π_eq` gives a neighborhood `W ⊆ V` of `x` on which the section lifts to `M`. This uses the covering sieve of lifts along the epimorphism `π`.

If a section of `M` over `V` is killed by `π`, `Stacks.SheafOfModules.exists_eq_of_cokernel_π_eq_zero` gives such a neighborhood on which it lifts to `N` along `φ`. The proof uses the exactness of the underlying short complex of abelian sheaves to obtain a covering sieve of local lifts. Neither assertion requires a lift over all of `V`. The space, the rings and the modules are in one universe `u`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CokernelLocalSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
