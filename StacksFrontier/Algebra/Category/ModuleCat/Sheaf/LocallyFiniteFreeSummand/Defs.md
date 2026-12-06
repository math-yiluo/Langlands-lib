# Locally direct summands of finite free modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyFiniteFreeSummand.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf F of modules on a ringed space (X, 𝒪_X), the predicate `Stacks.SheafOfModules.IsLocallyFiniteFreeSummand`, applied to X and F, means that for each point x there are an open neighbourhood U of x and a natural number n such that the restriction `F.over U` is a retract of the free module 𝒪_U^⊕n. The free sheaf is indexed by `ULift (Fin n)`. Both the neighbourhood and n may depend on x; no global splitting is required. The space is a `RingedSpace.{u, u}` and the modules are in the same universe `u`.

[Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV) uses this condition as a hypothesis, and [Tag 0FNW](https://stacks.math.columbia.edu/tag/0FNW) uses it as a conclusion.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 II 2.0 | `IsLocallyFiniteFreeSummand` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocallyFiniteFreeSummand/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
