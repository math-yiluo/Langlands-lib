# Integer tensor powers of the hyperplane sheaf

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjTwistTensorPow`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme `S` and `d : ℤ`, `twistOver n S d` is the degree-`d` twist on `ℙⁿ_S`: the pullback along `ℙⁿ_S ⟶ ℙⁿ_ℤ` of the twisting sheaf `𝒪(d)` of the integral model `Proj ℤ[T₀, …, Tₙ]`. `isInvertibleModule_twistOver` gives its invertibility by pullback from `isInvertibleModule_twistingSheaf_integralModel`. The polynomial ring is generated in degree one (`adjoin_degreeOne_integralModel`), so by `isIso_twistMultiplicationMap_integralModel` the multiplication map `𝒪(a) ⊗ 𝒪(b) ⟶ 𝒪(a + b)` on the integral model is an isomorphism (Tag 01MU there). Compatibility of pullback with tensor products then gives `twistOverMulIso : 𝒪(a) ⊗ 𝒪(b) ≅ 𝒪(a + b)` on `ℙⁿ_S`.

Two facts hold on any scheme: an invertible module isomorphic to its own tensor square is isomorphic to `𝒪_X` (`isoUnitModuleOfTensorSelfIso`), and two invertible modules with a common tensor inverse are isomorphic (`isoOfTensorUnitIso`). They give `twistZeroIsoUnit : 𝒪(0) ≅ 𝒪` and `twistOverNegIsoUnit : 𝒪(d) ⊗ 𝒪(-d) ≅ 𝒪`. `tensorPowModuleProjectiveTwistIso` identifies the `d`-th tensor power of the hyperplane sheaf with the degree-`d` twist for every integer `d`: positive powers by induction using multiplication (`tensorPowSuccIso`), zero from `twistZeroIsoUnit`, negative powers by uniqueness of tensor inverses (`tensorPowNegSuccIso`). No hypothesis on `S` is imposed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjTwistTensorPow.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjTwistTensorPow.twistOver_one`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
