# Twisting bundles and projective-space immersion data

Module `StacksFrontier.AlgebraicGeometry.AmpleProjectiveImmersion.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`twistingSheafAtUniverse n` is `𝒪(1)` on the integral model `ℙⁿ_ℤ` (in the universe of the base), and `projectiveSpaceTwistingSheaf n S` is its pullback to `ℙⁿ_S`, the fibre product of `S` and `ℙⁿ_ℤ` over the terminal scheme. For `f : X ⟶ S` and `g : X ⟶ ℙⁿ_ℤ`, `liftOver f g : X ⟶ ℙⁿ_S` is the induced morphism; it lies over `S` (`liftOver_fst`), every morphism to `ℙⁿ_S` over `S` is of this form (`liftOver_eq`), and `liftOverTwistIso` identifies the pullback of `𝒪(1)` along `liftOver f g` with its pullback along `g`. `tensorPowerModule` is the tensor power of Tag 01CU of an invertible module, the library's other construction of the powers, with the invertibility class converted.

`HasImmersionTwist f M` says that `M` is `𝒪(1)` pulled back along an immersion `liftOver f g`; `HasImmersionTwistOver f M` says the same for an immersion `X ⟶ ℙⁿ_S` lying over `S`. `hasImmersionTwist_iff` proves them equivalent. `EventualImmersionTwist f pow` asks for this for all large members of a family `pow`, and `ImmersionTwistGap f L pow` is the implication from `L` ample and `f` locally of finite type to it. `exists_immersion_projectiveSpaceOver_of_isAmple'` unpacks `ImmersionTwistGap` for the family `Stacks.Ample.tensorPowModule` into a natural number `d₀ ≥ 1` and, for each `d ≥ d₀`, an immersion `X ⟶ ℙⁿ_S` over `S`, with `n` depending on `d`, pulling `𝒪(1)` back to `L^⊗d`. This is the statement of Tag 01VS with its conclusion taken as the hypothesis `ImmersionTwistGap`; the file does not prove it.

The module docstring also lists the immersion criterion for a morphism into a fibre product and the form of the statement for `tensorPowerModule`; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleProjectiveImmersion/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 15 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.AmpleProjectiveImmersion.exists_immersion_projectiveSpaceOver_of_isAmple`, `Stacks.AmpleProjectiveImmersion.hasImmersionTwist_pullback_of_isImmersion`, `Stacks.AmpleProjectiveImmersion.isImmersion_lift`, `Stacks.AmpleProjectiveImmersion.isImmersion_liftOver_of_isImmersion`, `Stacks.AmpleProjectiveImmersion.isImmersion_liftOver_of_isImmersion_integralModel`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
