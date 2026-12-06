# Computing the derived dual of the divisor quotient on the ambient scheme

Module `StacksFrontier.AlgebraicGeometry.Duality.EffectiveCartierDerivedSheafHomIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `i : D ⟶ X` be an effective Cartier divisor with normal sheaf `N = i^*𝒪_X(D)`. Write `Stacks.Divisors.derivedDual` for R𝓗om_{𝒪_X}(-, 𝒪_X) on D(𝒪_X), read at the local instance `HasDerivedCategory.standard` (priority 10000). The isomorphism `Stacks.Divisors.idealDerivedSheafHomIso` computes the derived dual of `i_*𝒪_D` in degree zero: it is `i_*N` placed in degree one.

Dualizing the ideal sequence `Stacks.Divisors.idealShortComplex` (short exact by `Stacks.Divisors.idealShortComplex_shortExact`) gives a distinguished triangle. The derived duals of the invertible ideal sheaf and of the structure sheaf are 𝒪_X(D) and 𝒪_X in degree zero (`Stacks.Divisors.idealDualIso`, `Stacks.Divisors.structureDualIso`). Under these identifications, `Stacks.Divisors.structureDualIso_comp` shows that the dual of the ideal inclusion is the canonical section map `𝒪_X ⟶ 𝒪_X(D)` of the normal sequence; it rests on the naturality in the source of the single-degree Hom identifications for invertible sheaves on a ringed site and on `Stacks.Divisors.internalHomPre_divisorIdealMap_eq`. The rotated dual triangle and the normal sequence agree on their first two terms and first map, so `isoTriangleOfIso₁₂` identifies their third terms up to the indicated shift. `Stacks.Divisors.pushforwardStructureSheafIso` identifies the derived pushforward of the structure sheaf of `D` with `i_*𝒪_D` in degree zero. The module docstring also announces the isomorphism R𝓗om(𝒪_D, 𝒪_X) ≅ N[-1] in D(𝒪_D) of Tag 0B4B and its descent along `i_*`, which are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 X 5.2.2 | `idealShortComplex_shortExact` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/EffectiveCartierDerivedSheafHomIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 17 are kept. The 4 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.isoSingleOfFullyFaithful`, `Stacks.Divisors.derivedSheafHomExactSupportIsoNormalShift`, `Stacks.Divisors.normalSheafShiftIsoDerivedSheafHomExactSupport`, `Stacks.Divisors.pushforwardDerivedSheafHomExactSupportIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
