# Finite locally free modules are flat of finite presentation

Module `StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Module`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Module.isFiniteLocallyFree_iff`: a module `M` over a commutative ring `R` is finite locally free if and only if it is of finite presentation and flat. Here finite locally free, `Module.IsFiniteLocallyFree R M`, means that there are elements `f_i` generating the unit ideal such that localizing `R` and `M` at each `f_i` makes the localized module finite and free over the localized ring. The ring and the module live in the same universe.

One direction is local-to-global: finite presentation and flatness are read off the localizations (`Module.FinitePresentation.of_localizationSpan`, `Module.flat_of_localized_span`), since a finite free module over a localization is projective, hence finitely presented, over it, and flat over `R` by transitivity of flatness. Conversely, a flat module of finite presentation is free over each local ring `R_p`, and finite presentation spreads this freeness to a basic open neighbourhood `D(a)` of `p`; these elements `a`, one for each prime, generate the unit ideal.

The docstring calls this the commutative-algebra content of Tag 02KB.

References: Tag 00NX, Tag 02KB.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/Module.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
