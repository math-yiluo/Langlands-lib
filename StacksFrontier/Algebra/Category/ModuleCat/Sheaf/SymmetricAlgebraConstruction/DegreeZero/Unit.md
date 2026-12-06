# Sheafification of the free rank-one module

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricAlgebraConstruction.DegreeZero.Unit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `α : R₀ ⟶ R` be a locally bijective map from a ring presheaf to a ring sheaf. In the common ring and module section universe, assume weak sheafification of abelian groups with the local-bijectivity characterization of maps inverted by sheafification. The isomorphism `PresheafOfModules.sheafificationObjUnitIso` identifies the sheafified free rank-one `R₀`-module with the free rank-one `R`-module sheaf.

`sheafificationHomEquiv_app` reads the sheafification hom-equivalence on a local section: the presheaf morphism corresponding to `f` is the sheafification unit followed by `f`.

The map `unitRestrictScalarsHom` sends `1` to `1` in the target with scalars restricted along `α`. Its adjunct `sheafificationObjUnitHom` sends the sheafification-unit image of `1` to `1` by `sheafificationObjUnitHom_app_one`. The inverse `sheafificationObjUnitInv` reverses this formula on sections by `sheafificationObjUnitInv_app_one`. The two composites are identities because maps from a free rank-one module are determined by the image of its unit section, using the sheafification adjunction for the composite on the sheafified presheaf. The module docstring also lists as results the naturality of the sheafification unit on local sections and the value of the isomorphism itself on `1`; neither lemma is in this file (for the forward map, `sheafificationObjUnitHom_app_one` gives that value).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricAlgebraConstruction/DegreeZero/Unit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 12 are kept. The 2 left out are not needed by the results for which the extract is made: `PresheafOfModules.sheafificationObjUnitIso_hom_one`, `PresheafOfModules.sheafifyUnit_naturality_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
