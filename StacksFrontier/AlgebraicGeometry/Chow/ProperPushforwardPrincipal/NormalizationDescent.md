# Function-field maps of birational morphisms

Module `StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.NormalizationDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a dominant morphism `f : X ⟶ S` of integral schemes that is birational, `bijective_dominantFunctionFieldMap_of_isBirational` proves that the induced function-field homomorphism is bijective. Dominance identifies the image of the generic point of `X` with the generic point of `S`; the map on function fields is the stalk map at that point, transported along this equality. A private lemma, `isIso_stalkMap_genericPoint_of_isBirational`, shows that birationality makes the stalk map at the generic point an isomorphism.

The module docstring also announces Stacks 02RU, that the degree ∑ₓ ordₓ(f)·[κ(x) : k] of a principal divisor on an integral proper curve over a field k vanishes, together with its cycle form, the norm of a bijective field extension and the dimension of the normalization; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/ProperPushforwardPrincipal/NormalizationDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 2 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.Chow.isIso_residueFieldMap_of_isIso_stalkMap`, `Stacks.Chow.norm_algebraMap_of_bijective`, `Stacks.Chow.principalDivisorDegree_eq_zero`, `Stacks.Chow.properPushforward_principalDivisorCycle_eq_zero_of_isCurve`, `Stacks.Chow.topologicalKrullDim_normalizationSchemeOverField`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
