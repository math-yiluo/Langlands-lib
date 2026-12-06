# The ratio relation between degree-one sections on Proj

Module `StacksFrontier.AlgebraicGeometry.TwistPullbackRatio.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`degreeSection_res_eq`: for a graded ring `𝒮` and p, q ∈ `𝒮 1`, on the standard open D₊(q) of `Proj 𝒮` the restriction of the degree-one section `degreeSection 𝒮 1 p` of 𝒪(1) (written `O1 𝒮`) equals the function p/q (through `Proj.awayToSection`) times the restriction of `degreeSection 𝒮 1 q`. This is checked pointwise in the local rings, where it reduces to p/1 = (p/q)·(q/1). The module docstring also announces the pullback of this identity along morphisms to Proj and its value for a pinned chart morphism; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistPullbackRatio/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 2 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.TwistPullbackRatio.appLE_awayToSection`, `Stacks.TwistPullbackRatio.appLE_coordFraction`, `Stacks.TwistPullbackRatio.coordFraction`, `Stacks.TwistPullbackRatio.coordSectionOn`, `Stacks.TwistPullbackRatio.pbSec`, `Stacks.TwistPullbackRatio.pbSec_coordSectionOn`, `Stacks.TwistPullbackRatio.pbSec_eq`, `Stacks.TwistPullbackRatio.pbSec_smul`, `Stacks.TwistPullbackRatio.projAwayHom_coordFraction`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
