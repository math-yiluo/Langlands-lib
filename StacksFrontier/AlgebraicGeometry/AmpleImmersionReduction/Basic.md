# Two conditions for immersions defined by ample twists

Module `StacksFrontier.AlgebraicGeometry.AmpleImmersionReduction.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme morphism `f : X ⟶ S`, `TwistPullback f` is the statement: for every invertible module `M` on `X` and every family `s₀, …, sₙ` of global sections of `M` generating every stalk, every `p : X ⟶ ℙⁿ_S` lying over `f` that agrees on each nonvanishing open `X_{sᵢ}`, after projection to `ℙⁿ_ℤ`, with the chart morphism given by the ratios of the `s_k` to `sᵢ`, satisfies `M ≅ p^*𝒪(1)`. It records the twisting-sheaf comparison from Tag 01NE.

`ChartImmersion f L` is the condition that if `L` is ample and `f` is locally of finite type, some positive tensor power of `L` has a finite family generating every stalk and such that every morphism over `f` satisfying the same chart equations is an immersion. It refers to the whole morphism, not only to one chart restriction.

These are propositions used in the argument for Tag 01VS. The file defines them; it does not construct a morphism to projective space or deduce high-power immersion statements.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleImmersionReduction/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 2 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.AmpleImmersionReduction.TwistPassage`, `Stacks.AmpleImmersionReduction.exists_generating_hom_of_isAmple`, `Stacks.AmpleImmersionReduction.exists_immersion_projectiveSpaceOver_of_isAmple`, `Stacks.AmpleImmersionReduction.hasImmersionTwistOver_multiples_of_isAmple`, `Stacks.AmpleImmersionReduction.hasImmersionTwistOver_of_isAmple`, `Stacks.AmpleImmersionReduction.immersionTwistGap_of_chartImmersionTwist`, `Stacks.AmpleImmersionReduction.locallyOfFiniteType_of_hasImmersionTwistOver`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
