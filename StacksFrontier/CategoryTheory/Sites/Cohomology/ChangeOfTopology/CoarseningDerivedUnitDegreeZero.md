# The derived unit on modules placed in degree zero

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ChangeOfTopology.CoarseningDerivedUnitDegreeZero`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ Y` be a morphism of ringed topoi whose pullback `f^*` is exact, so that the derived adjunction `Lf^* ⊣ Rf_*` is available (with sheafification and enough-injectives hypotheses). `isIso_homology_derivedPushforwardUnit_app_single` shows `R⁰f_* = f_*`: the comparison `f_*P ⟶ Rf_*(P[0])` is invertible on `H⁰`, since `f_*` is left exact and is computed on K-injective resolutions. `isIso_homology_derivedUnit_app_singleFunctor_obj`: if the ordinary unit `N ⟶ f_*f^*N` is invertible, so is `H⁰` of the derived unit `N[0] ⟶ Rf_*Lf^*(N[0])`. `isIso_derivedUnit_app_singleFunctor_obj_of_isZero`: if moreover `Hᵖ(Rf_*Lf^*(N[0]))` vanishes for p > 0, the derived unit at `N[0]` is an isomorphism; negative degrees vanish because both derived functors preserve boundedness below.

`isIso_derivedUnit_app_singleFunctor_obj_imageOfLE` applies this to the comparison morphism ε of a ringed site for a coarser topology J′ ≤ J: if A is closed under isomorphisms, every object has a J′-covering by members of B, and `Hᵖ_J(U, F) = 0` for U in B, p > 0 and F in A, then the derived unit is invertible at `N[0]` for every N in the image class A′. The ordinary unit is invertible because N lies in the essential image of ε_*, and the higher vanishing is Tag 072W for ε^*N, which lies in A.

The module docstring also announces a natural isomorphism `R⁰f_* ≅ f_*` that is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ChangeOfTopology/CoarseningDerivedUnitDegreeZero.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPushforwardZeroNatIso`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
