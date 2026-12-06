# Local ring properties on affine open subschemes

Module `StacksFrontier.AlgebraicGeometry.NagataNormalization.LocalProperty`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative-ring property P, `AlgebraicGeometry.IsLocally.forall_affineOpens` upgrades the existence of a P-affine neighbourhood at each point to P(Γ(X,U)) for every affine open U, assuming `CommRing.PropertyIsLocal P`. Its two conditions are preservation by localization at one element and descent along principal opens whose defining elements generate the unit ideal.

The proof applies the affine communication lemma to the cover by chosen neighbourhoods. `CommRing.PropertyIsLocal.of_ringEquiv` regards a ring isomorphism as localization at 1; it identifies the localization models in the descent step. `CommRing.isNagataRing_propertyIsLocal` proves the two conditions for `StacksIsNagataRing` (Tags 032U and 032V), yielding `IsNagataScheme.isNagataRing_sections`. Only this one implication is proved: the module docstring also announces equivalent reformulations, inheritance by open subschemes and the universally Japanese case, which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NagataNormalization/LocalProperty.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 5 are kept. The 10 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isLocally_iff_exists_affineOpenCover`, `AlgebraicGeometry.isLocally_iff_exists_openCover`, `AlgebraicGeometry.isLocally_iff_forall_affineOpens`, `AlgebraicGeometry.isLocally_open`, `CommRing.isUniversallyJapaneseRing_propertyIsLocal`, `isNagataScheme_iff_isLocally`, `isNagataScheme_open`, `isNagataScheme_tfae`, `isUniversallyJapaneseScheme_open`, `isUniversallyJapaneseScheme_tfae`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
