# Surjectivity on sections from vanishing in degree one

Module `StacksFrontier.AlgebraicGeometry.AmpleH1Vanishing.SectionsEpi`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive left exact functor `F` between abelian categories with enough injectives in the source, `epi_map_g_of_isZero_rightDerived_one` says that a short exact sequence `0 → A → B → C → 0` gives an epimorphism `F(B) → F(C)` if `R¹F(A) = 0`. In the long exact sequence the connecting map out of `R⁰F(C)` is zero because its target vanishes; exactness therefore makes `R⁰F(B) → R⁰F(C)` epi. The isomorphism `R⁰F ≅ F` for a left exact functor transports this to the original map.

`epi_moduleGlobalSections_map_of_isZero_rightDerived_one` applies this result to global sections of sheaves of modules on a scheme, valued in modules over the ring of global sections. The vanishing is a hypothesis, not a conclusion. The module docstring also lists a result that the image of the sequence stays short exact; it is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 II 2.1.2 | `epi_moduleGlobalSections_map_of_isZero_rightDerived_one` | b) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleH1Vanishing/SectionsEpi.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.SectionsEpi.shortExact_map_of_isZero_rightDerived_one`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
