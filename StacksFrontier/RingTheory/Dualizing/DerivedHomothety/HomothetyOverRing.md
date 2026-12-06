# Transporting homothety through a scalar-ring isomorphism

Module `StacksFrontier.RingTheory.Dualizing.DerivedHomothety.HomothetyOverRing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `e : S ≃+* R` be an isomorphism of commutative rings and `I` a complex of `R`-modules.

- `Dualizing.endomorphismComplexRestrictScalarsMap`: restriction of scalars along `e`, applied to cochains termwise, maps the lifted endomorphism complex of `I` to that of its restriction; it is an isomorphism (`isIso_endomorphismComplexRestrictScalarsMap`), since restriction along a ring isomorphism is an equivalence.
- `Dualizing.liftedRingIsoHom`: the isomorphism `ULift R ≅ ULift S` of degree-0 sources induced by `e` (`isIso_liftedRingIsoHom`).
- `Dualizing.homothety_restrictScalars`: the square formed by the two scalar homotheties and these maps commutes; both composites send `a` to `a • 𝟙`.
- `Dualizing.quasiIso_homothety_restrictScalars`: if the scalar homothety of `I` is a quasi-isomorphism, so is that of its restriction.
- `Dualizing.isIso_derivedHomothety_of_restrictScalars_isDualizingComplex`: if `R` is Noetherian and `ω` is a dualizing complex over `R`, then for any model-level derived-Hom adjunction `d` over `S`, the derived homothety of `d` at the restriction of `ω` to `S` is invertible. Restriction carries a bounded complex of injectives representing `ω` to one, with quasi-isomorphic homothety, and `isIso_derivedHomothety_of_injectiveRepresentative` applies.

The module docstring also announces two corollaries for the adjunction over a ring, which the file does not hold.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DerivedHomothety/HomothetyOverRing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `Dualizing.isIso_derivedHomothety_overRing_of_isDualizingComplex`, `Dualizing.isIso_evaluation_self_overRing_of_isDualizingComplex`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
