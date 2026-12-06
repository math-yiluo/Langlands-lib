# Recognizing and transporting scalar extension

Module `StacksFrontier.AlgebraicGeometry.AffineOpenSectionsBaseChange.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a homomorphism `f : R → S` of commutative rings with the R-action on N agreeing with restriction of scalars from S, `AlgebraicGeometry.ModuleCat.isBaseChange_of_extendScalarsIso` recognizes `g : M → N` as a base change if an S-linear isomorphism from extension of scalars carries `1 ⊗ m` to `g(m)`. The stipulated R-algebra structure on S is the one induced by f.

`AlgebraicGeometry.IsBaseChange.of_linearEquiv` transports a base-change map `M → N` along equivalences M′ ≅ M over R and N′ ≅ N over S that intertwine it with M′ → N′. Both target R-actions agree with restriction of scalars. Compose the scalar-extension isomorphism with the induced isomorphism on tensor products and the inverse target equivalence. The module docstring announces the base change of sections of a quasi-coherent module along an inclusion of affine opens (Tag 01I9) and its pushout and pullback forms; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineOpenSectionsBaseChange/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 2 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Hom.appLE_id`, `AlgebraicGeometry.affineRestrictSectionsBaseChangeIso`, `AlgebraicGeometry.affineRestrictSectionsBaseChangeIso_hom_one_tmul`, `AlgebraicGeometry.isBaseChange_restrict_of_isAffineOpen`, `AlgebraicGeometry.isPullback_SpecMap_sections_of_isAffineOpen`, `AlgebraicGeometry.isPushout_commRingCat_sections_of_isAffineOpen`, `AlgebraicGeometry.isPushout_sections_of_isAffineOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
