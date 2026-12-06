# Derived extension along a quasi-isomorphism of DG algebras

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedEquivalenceQuasiIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a homomorphism φ : A → B of DG algebras over a commutative ring R (ring, algebras and modules in one universe), `DifferentialGradedAlgebra.Hom.cocycleMap` applies φ to a homogeneous cocycle, and `Hom.cohomologyMap` descends this to Hᵏ(A) → Hᵏ(B) because φ commutes with the differential. In the regular (A,B)-bimodule, `cocycleAction_regular` identifies the action with left multiplication by φ(a). Thus `cohomologyEndomorphismComparison_regular` factors the comparison through Hᵏ(B) and its identification with Hom in D(B) from B to B[k], so `bijective_cohomologyEndomorphismComparison_regular_iff` shows that the comparison is bijective in degree k exactly when Hᵏ(φ) is.

If the cohomology maps are bijective in every degree, `DifferentialGraded.Bimodule.derivedExtensionEquivalence` gives D(A) ≌ D(B), with derived restriction of scalars as inverse. It is `derivedTensorEquivalence` for the regular bimodule, whose hypotheses hold because the class of B is compact (`isCompactObject_q_regular`) and a weak generator of D(B), and the comparison is bijective by the previous result; the derived Hom inverse is replaced by its naturally isomorphic restriction functor. `derivedExtensionEquivalence_functor` identifies the forward functor with derived extension of scalars. The module docstring also lists the R-linearity of the equivalence and the multiplicativity of the map on cohomology; neither is in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09S6](https://stacks.math.columbia.edu/tag/09S6) | `derivedExtensionEquivalence` | the equivalence of triangulated categories with restriction of scalars as quasi-inverse |
| [09S6](https://stacks.math.columbia.edu/tag/09S6) | `derivedExtensionEquivalence_functor` | the functor of the equivalence is extension of scalars |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedEquivalenceQuasiIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 11 are kept. The 9 left out are not needed by the results for which the extract is made: `DifferentialGraded.Bimodule.derivedExtensionEquivalence_inverse`, `DifferentialGraded.Bimodule.derivedExtensionEquivalence_linear`, `DifferentialGraded.Bimodule.isEquivalence_derivedTensorFunctor_regular`, `DifferentialGradedAlgebra.Hom.cocycleMap_cocycleMul`, `DifferentialGradedAlgebra.Hom.cocycleMap_cocycleOne`, `DifferentialGradedAlgebra.Hom.cohomologyMap_cocycleMul`, `DifferentialGradedAlgebra.Hom.cohomologyMap_cocycleOne`, `DifferentialGradedAlgebra.cocycleMul`, `DifferentialGradedAlgebra.cocycleOne`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
