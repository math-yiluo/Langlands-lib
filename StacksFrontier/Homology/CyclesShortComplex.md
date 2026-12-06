# Cycle sequences as a test for acyclicity after applying a functor

Module `StacksFrontier.Homology.CyclesShortComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For indices i, j of a homological complex K in an abelian category, `HomologicalComplex.stacksCyclesShortComplex` is the short complex Zⁱ(K) → Kⁱ → Zʲ(K) formed by the inclusion of the cycles and the differential factored through the cycles in degree j. `cyclesShortComplex_shortExact`: if `c.Rel i j` and K is exact at j, this sequence is short exact; the second map is an epimorphism by `epi_toCycles_of_exactAt`.

`CochainComplex.acyclic_mapHomologicalComplex_of_cyclesShortExact`: for a ℤ-indexed cochain complex K and a functor F between abelian categories that preserves zero morphisms, if F sends every cycle sequence at (i, i + 1) to a short exact sequence, then F(K) is acyclic. Neither exactness of F nor acyclicity of K is assumed. At degree n, F(Zⁿ(K)) is a kernel of the outgoing differential of F(K), and the incoming differential factors through it by an epimorphism; `CategoryTheory.ShortComplex.exact_of_epi_of_isKernel` (a short complex is exact when its first map is an epimorphism followed by a kernel of its second map) concludes.

The module docstring also announces a version for ℕ-indexed chain complexes and a form of the hypothesis via a class of objects stable under kernels of epimorphisms; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/CyclesShortComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 12 are kept. The 3 left out are not needed by the results for which the extract is made: `ChainComplex.acyclic_mapHomologicalComplex_of_cyclesShortExact`, `ChainComplex.acyclic_mapHomologicalComplex_of_prop`, `ChainComplex.prop_cycles_of_acyclic`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `HomologicalComplex.cyclesShortComplex` is `HomologicalComplex.stacksCyclesShortComplex` here; `HomologicalComplex.cyclesShortComplex_X₁` is `HomologicalComplex.stacksCyclesShortComplex_X₁` here; `HomologicalComplex.cyclesShortComplex_X₂` is `HomologicalComplex.stacksCyclesShortComplex_X₂` here; `HomologicalComplex.cyclesShortComplex_X₃` is `HomologicalComplex.stacksCyclesShortComplex_X₃` here; `HomologicalComplex.cyclesShortComplex_f` is `HomologicalComplex.stacksCyclesShortComplex_f` here; `HomologicalComplex.cyclesShortComplex_g` is `HomologicalComplex.stacksCyclesShortComplex_g` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
