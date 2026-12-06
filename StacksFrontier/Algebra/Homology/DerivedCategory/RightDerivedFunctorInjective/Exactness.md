# Injective resolutions and exactness on the bounded-below derived category

Module `StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.Exactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F : A ⥤ B be additive between abelian categories with chosen derived categories, with enough injectives in A. For a right derived functor RF : D⁺(A) ⥤ D⁺(B) of K⁺(F) followed by localization, with unit α, `isTriangulated_of_isRightDerivedFunctor_mapHomotopyCategoryPlus` proves that RF is triangulated, given a shift comparison on RF (`[RF.CommShift ℤ]`) and compatibility of α with shift (`[NatTrans.CommShift α ℤ]`). The unit α is invertible on bounded-below complexes of injectives, and every arrow of D⁺(A) is isomorphic to the image of an arrow between such complexes (`LocalizerMorphism.essSurj_mapArrow_functor_comp`), so RF is exact because K⁺(F) followed by localization is.

`rightDerivedPlus F i` is RⁱF(X) = Hⁱ(RF(X[0])) for the chosen right derived functor `F.rightDerivedFunctorPlus` and i ∈ ℤ. By `isZero_rightDerivedPlus_obj_injective` it vanishes on injective X for i ≠ 0, for any additive F. For any right derived functor (RF, α), the negative functors vanish, R⁰F is left exact, and the canonical comparison F ⟶ R⁰F, that is H⁰ of α at the complexes X[0], is invertible at every X exactly when F is left exact (`isZero_and_preservesFiniteLimits_and_isIso_iff_preservesFiniteLimits`). Nonnegative injective resolutions give negative vanishing; the degree-zero calculation uses the kernel of the differential between the first two injective terms and, for a left exact F, preservation of that kernel (`isIso_app_of_isLimit_kernelFork`).

`rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus` characterizes `F.stacksRightAcyclic X` by invertibility of the degree-zero comparison at X and vanishing of all RⁱF(X) for i > 0. For left exact F, the vanishing suffices.

Along the way the file records comparison isomorphisms used elsewhere: F commutes with placing an object in a single degree, on homotopy categories (`mapHomotopyCategorySingleFunctor`, `mapHomotopyCategoryPlusSingleFunctor`) and after localization to D⁺ (`mapSingleFunctorCompQhIsoOfDegree`, with degree-zero case `mapSingleFunctorCompQhIso`); `rightDerivedZeroSourceIso` and `rightDerivedZeroTargetIso` identify the source and target of H⁰(α) at the complexes X[0] with F and R⁰F; and `exists_distTriang_singleFunctor` gives the distinguished triangle in D⁺(A) of a short exact sequence placed in degree zero.

The module docstring also describes results that are not in this file: the right derived functor being defined at bounded-below complexes of injectives without enough injectives, the two-out-of-three property of acyclic objects, Leray's acyclicity lemma, the δ-functor and acyclic resolutions.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 1.2.2 | `isTriangulated_of_isRightDerivedFunctor_mapHomotopyCategoryPlus` | (ii), special case |
| EGA | 0 13.6.1 | `rightDerivedPlus` |  |
| SGA | 4½ Etat_0 4.1 | `rightDerivedPlus` | right derived R^iF |
| SGA | 4½ Etat_0 4.1.5 | `rightDerivedPlus` | R^i f |
| EGA | 0 17.2.2 | `isZero_rightDerivedPlus_obj_injective` | (ii), special case |
| SGA | 2 VIII 1.4 | `exists_quasiIso_injective_single` | special case |
| SGA | 2 IV 1.1 | `isZero_and_preservesFiniteLimits_and_isIso_iff_preservesFiniteLimits` |  |
| SGA | 4 V 0.4 | `rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/Exactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 39 declarations of the source file 35 are kept. The 4 left out are not needed by the results for which the extract is made: `CategoryTheory.CostructuredArrow.mkIdTerminalOfBijective`, `HomotopyCategory.Plus.hasPointwiseRightDerivedFunctorAt_of_injective`, `HomotopyCategory.isKInjective_as_of_plus`, `HomotopyCategory.plus_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 8 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
