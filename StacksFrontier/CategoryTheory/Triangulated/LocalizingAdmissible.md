# Right admissibility of a localizing closure

Module `StacksFrontier.CategoryTheory.Triangulated.LocalizingAdmissible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `C` be a triangulated category with coproducts indexed by `Type v`, its morphism universe, and `G : ι → C` with `ι : Type v` a family whose preadditive corepresentables `preadditiveCoyoneda.obj (op (G i))` preserve these coproducts. Let `N` be the localizing closure `(ofObj G).stacksLocalizingClosure`, and `localizingClosureGen G i` the object `G i` read in `N`. The generators keep this property inside `N`, and they detect objects there after taking shifts (`isZero_of_rightOrthogonal_shiftClosure_localizingClosureGen`): an object of `N` orthogonal to the shifted generators is orthogonal to all of `N` (`rightOrthogonal_localizingClosure_iff`), hence to itself, and so is zero (`isZero_of_prop_of_rightOrthogonal`).

By `isRightAdmissible_localizingClosure`, the inclusion of `N` has a right adjoint; the proof applies the Brown representability result `Pretriangulated.exists_isTriangulated_rightAdjoint_of_compactlyGenerated` to that inclusion. Consequently, by `extensionProduct_localizingClosure_rightOrthogonal_eq_top`, every object of `C` is the middle of a distinguished triangle with first object in `N` and third object in its right orthogonal; this is read off from the equivalent conditions of `tfae_isRightAdmissible_isLeftAdmissible_extensionProduct_and_isEquivalence_ι_comp`.

The module docstring also announces that the right orthogonal of `N` is left admissible, that `N` is the left orthogonal of it, and that it is equivalent to the Verdier quotient by `N`. The first two appear only as a conjunct of the private lemma `tfae_localizingClosure_rightOrthogonal`; the equivalence is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/LocalizingAdmissible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 8 are kept. The 3 left out are not needed by the results for which the extract is made: `CategoryTheory.ObjectProperty.isEquivalence_rightOrthogonal_localizingClosure_ι_comp`, `CategoryTheory.ObjectProperty.isLeftAdmissible_rightOrthogonal_localizingClosure`, `CategoryTheory.ObjectProperty.localizingClosure_eq_leftOrthogonal_rightOrthogonal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
