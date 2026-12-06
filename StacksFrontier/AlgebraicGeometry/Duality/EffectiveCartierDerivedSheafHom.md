# The normal exact sequence of an effective Cartier divisor

Module `StacksFrontier.AlgebraicGeometry.Duality.EffectiveCartierDerivedSheafHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `D : X.IdealSheafData` be an effective Cartier divisor with closed immersion i = `D.subschemeι` : D ⟶ X. The definition `Stacks.Divisors.normalShortComplex` is the short complex 0 ⟶ 𝒪_X ⟶ 𝒪_X(D) ⟶ i_*i^*𝒪_X(D) ⟶ 0, and `Stacks.Divisors.normalShortComplex_shortExact` proves it short exact. The first map is multiplication by the canonical section and the second is the unit of the pullback–pushforward adjunction. Since the section is regular and has zero scheme D, the exact sequence of a regular section (Tag 0C6K) applies. The abbreviation `Stacks.Divisors.closedQuotient` packages i as a closed quotient morphism of ringed spaces. The module docstring also announces the comparison morphism 𝒩[-1] ⟶ R𝓗om(𝒪_D, 𝒪_X) of Tag 0B4B and the map of Tag 0AA4 built from it, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/EffectiveCartierDerivedSheafHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 3 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.Divisors.normalExtensionClass`, `Stacks.Divisors.normalSheafShiftToDerivedSheafHomExactSupport`, `Stacks.Divisors.normalShiftToDerivedSheafHomExactSupport`, `Stacks.Divisors.normalShiftToDerivedSheafHomExactSupport_adjunct`, `Stacks.Divisors.normalTensorDerivedPullback`, `Stacks.Divisors.normalTensorDerivedSheafHomMap`, `Stacks.Divisors.normalTensorDerivedSheafHomMap_mate`, `Stacks.Divisors.pushforwardNormalShiftToStructureSheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
