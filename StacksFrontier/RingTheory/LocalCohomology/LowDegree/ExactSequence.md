# Low-degree exactness from localization triangle data

Module `StacksFrontier.RingTheory.LocalCohomology.LowDegree.ExactSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a commutative ring, `I` a finitely generated ideal, `U = Spec A ∖ V(I)` and `M` an `A`-module in a universe independent of that of `A`. `sectionsModule` gives the locally fractional sections of `M` the action of the locally fractional sections of `A`, and `associatedSheaf A M` is the resulting sheaf of modules on `Spec A`; `complementTilde A I M` is its restriction to `U`. `localCohomologyModule A I hI M i` is the degree-`i` cohomology of `RΓ_{V(I)}(M[0])` in the coreflection model of Stacks 0A6Q, `localCohomologyOnModules` is `M ↦ RΓ_{V(I)}(M[0])`, and `localCohomologyZeroToModule` is the map `H⁰_I(M) → M` induced by the counit.

The structure `LocalizationTriangleData A I hI` consists of a functor `complement`, natural transformations `restriction` and `boundary` making the triangle `RΓ_{V(I)}(M[0]) → M[0] → complement M → RΓ_{V(I)}(M[0])[1]` with the counit as first map distinguished for every `M`, a natural `A`-linear identification `sectionsIso` of `H⁰(complement M)` with the sections of `complementTilde A I M` on `U`, and the formula `restriction_eq` saying that the induced map sends `m` to `m/1`. The file does not construct such data.

Given such data `D` and an isomorphism `e : F ≅ complementTilde A I M`, `restrictionToComplement` is the map `M → Γ(U, F)` (`restrictionToComplement_apply`: it sends `m` to the image of `m/1`) and `localizationBoundary` the connecting map `Γ(U, F) → H¹_I(M)`. From the long exact cohomology sequence of the triangle, `exact_localCohomologyZeroToModule_restrictionToComplement` and `exact_restrictionToComplement_localizationBoundary` give exactness at `M` and at `Γ(U, F)`, and `localizationBoundary_surjective` gives surjectivity onto `H¹_I(M)`, because `M[0]` has no cohomology in degree one (`isZero_homologyFunctor_one_singleFunctor_obj`). Injectivity of `H⁰_I(M) → M` does not follow from the triangle alone and is not proved here. The comparison with Mathlib's `tilde` and the naturality of the boundary, announced in the module docstring, are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/LowDegree/ExactSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 26 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.LocalCohomology.LocalizationTriangleData.triangleMap`, `Stacks.LocalCohomology.associatedSheaf_eq_tilde`, `Stacks.LocalCohomology.localCohomologyDerived`, `Stacks.LocalCohomology.localizationBoundary_naturality`, `Stacks.LocalCohomology.sectionsModule_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
