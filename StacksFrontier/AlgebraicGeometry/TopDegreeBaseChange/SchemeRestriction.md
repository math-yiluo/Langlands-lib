# Higher direct images commute with restricting to an open target

Module `StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.SchemeRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes f : X ⟶ Y and an open V of Y, restricting the p-th higher direct image along f to V agrees with the p-th higher direct image along f ∣_ V of the module restricted to f⁻¹(V) (Tag 01E5). The scheme-level module restriction is the ringed-space one (`restrictFunctor_eq_moduleRestriction`) and f ∣_ V is the ringed-space restricted morphism (`toShHom_morphismRestrict`), so the file transfers the ringed-space comparison: `higherDirectImageRestrictIso` is a natural isomorphism for the ℕ-indexed derived functors, `rightDerivedPlusRestrictIso` the same for the ℤ-indexed `rightDerivedPlus` in a natural-number degree, and `rightDerivedPlusRestrictObjIso` its component at a module.

A stalk of a module at a point of V agrees with the stalk of its restriction there, so a module whose restriction to V is zero has zero stalks on V (`isZero_stalk_of_isZero_restrict`). Thus vanishing of the restricted higher direct image in a degree p ≥ 0 gives vanishing of the stalk of Rᵖf_*F at each point of V (`isZero_stalk_of_isZero_rightDerivedPlus_restrict`).

`Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_stalk_rightDerivedPlus_of_affine_base` is part (1) of Tag 0E7D under a hypothesis: for f proper, a point y whose fibre has dimension at most d, and F quasi-coherent, the stalk at y of Rⁱf_*F vanishes for i > d, granted that every proper morphism to an affine scheme with all fibres of dimension at most d has vanishing higher direct images of quasi-coherent modules above d. The proof takes the affine neighbourhood of y given by part (2) under the same hypothesis and applies the stalk statement.

## Watch for

The module docstring also announces equalities of the two spellings of the structure sheaf, naturality lemmas for the objectwise comparison, and two functor equalities along which it says `higherDirectImageRestrictIso` is transported; these are not in the file, and `higherDirectImageRestrictIso` is built by rewriting the goal with `restrictFunctor_eq_moduleRestriction` and `toShHom_morphismRestrict`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/SchemeRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 8 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
