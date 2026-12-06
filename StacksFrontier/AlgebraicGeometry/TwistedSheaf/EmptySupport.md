# Cohomology and Euler characteristic of a zero module

Module `StacksFrontier.AlgebraicGeometry.TwistedSheaf.EmptySupport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive functor between abelian categories whose source has injective resolutions, `Functor.isZero_rightDerived_obj_of_isZero` sends a zero object to zero under every right derived functor, including in degree zero. It is `Functor.isZero_rightDerived_obj` of `StacksFrontier.Algebra.Homology.RightDerivedBiprod`, restated: a zero object is its own injective resolution, zero in every degree.

`isZero_cohomologyOverField_of_isZero` applies this to the derived functors of global sections on a scheme over k, which are then restricted to k-modules. When the scheme is proper over k and the indicated module sheaf is coherent and zero, `eulerCharacteristic_eq_zero_of_isZero` gives Euler characteristic zero since every cohomology finrank in the alternating sum vanishes.

The module docstring also announces the empty-support case of Tag 0BEM and the lemmas leading to it; those are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 13.7.7.4 | `Functor.isZero_rightDerived_obj_of_isZero` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistedSheaf/EmptySupport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 3 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_eulerPolynomial_twistedSheaf_of_supp_eq_empty`, `AlgebraicGeometry.isZero_twistList_of_isZero`, `AlgebraicGeometry.isZero_twistedSheaf_of_isZero`, `AlgebraicGeometry.topologicalKrullDim_supp_eq_bot_iff`, `CategoryTheory.Equivalence.isZero_functor_obj`, `Stacks.SheafOfModules.isZero_tensorSheaf_of_isZero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
