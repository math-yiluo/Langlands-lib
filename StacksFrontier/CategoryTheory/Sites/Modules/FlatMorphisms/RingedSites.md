# Universe-lifted flatness for maps of ring sheaves

Module `StacksFrontier.CategoryTheory.Sites.Modules.FlatMorphisms.RingedSites`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`commRingCatULift` lifts commutative rings to a larger universe through `ULift`, and `sheafULift` applies this lift to sheaves of commutative rings on a site `C : Type u` with morphisms in `v`, landing in `Sheaf J CommRingCat.{max w u v}`; the lift preserves the sheaf condition. The abbreviation `IsFlatMapULift` says that a morphism of sheaves of commutative rings is flat (`IsFlatMap`) after this lift.

The lemmas supply what this needs in a universe `z` of sections containing the site (stated with `UnivLE` hypotheses): `wEqualsLocallyBijective_addCommGrpCat` (the morphisms of abelian presheaves inverted by sheafification are the locally bijective ones), `hasSheafify_commRingCat` (sheafification of presheaves of commutative rings exists), and `isRightAdjoint_sheafPushforwardContinuous_commRingCat` (for a continuous functor `G : C ⥤ D` between sites of the same universes, the direct image of sheaves of commutative rings is a right adjoint).

The module docstring also announces the inverse-image form of the structure map of a morphism of ringed sites and flatness of such a morphism; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/FlatMorphisms/RingedSites.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 6 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.Hom.IsFlat`, `AlgebraicGeometry.RingedSite.Hom.fsharpPullbackULift`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
