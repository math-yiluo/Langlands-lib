# Perfect complexes on a ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose rings lie in the universe u and whose underlying space lies in the universe v; module sections are taken in v. `IsPerfectComplex E`, for a ℤ-indexed cochain complex E of sheaves of 𝒪_X-modules, says that there is a family of opens Uᵢ, indexed by a type in the universe v, with supremum the whole space, such that for each i some strictly perfect complex P on Uᵢ (bounded, with terms direct summands of finite free modules) has a quasi-isomorphism P → E|_{Uᵢ}. Restriction is `restrictModules` of the file on pseudo-coherence. `IsPerfect K`, for an object K of the derived category (in a chosen localization universe d), asks for a perfect complex E with Q(E) ≅ K.

Both definitions carry Tag 08CM. The module docstring also lists unfolding lemmas for the two predicates, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08CM](https://stacks.math.columbia.edu/tag/08CM) | `IsPerfectComplex` | perfect complexes |
| [08CM](https://stacks.math.columbia.edu/tag/08CM) | `IsPerfect` | perfect derived-category objects |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.PerfectComplexes.isClosedUnderIsomorphisms_isPerfect`, `Stacks.Cohomology.PerfectComplexes.isPerfectComplex_iff`, `Stacks.Cohomology.PerfectComplexes.isPerfect_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
