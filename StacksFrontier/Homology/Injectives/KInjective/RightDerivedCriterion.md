# Right-derived comparison on K-injective complexes

Module `StacksFrontier.Homology.Injectives.KInjective.RightDerivedCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Grothendieck abelian category `C`, `exists_kInjective_resolution_of_grothendieck` gives, for every cochain complex `K`, a quasi-isomorphism `K ⟶ I` with `I` K-injective, by evaluating the functorial resolution. Assuming `HasDerivedCategory C`, given `F` on the homotopy category and `RF` on the derived category with `α : F ⟶ Qh ⋙ RF` such that `RF` is a right derived functor of `F` along the quasi-isomorphisms, `rightDerivedUnit_isIso_at_kInjective` shows that `α` is invertible at the image of a K-injective `I`, by the pointwise derived-functor criterion.

For an additive functor `F : C ⥤ D` into an abelian `D` with a derived category, `homotopyUnit` reads a comparison `α` on cochain complexes through the homotopy quotient, and `complexUnit` turns it into a natural transformation `F.mapHomologicalComplex ⋙ Q ⟶ Q ⋙ RF` using the isomorphisms `quotientCompQhIso`. Its component is given by the three-factor formula `complexUnit_app` (proved by `rfl`). When `RF` is a right derived functor along `α`, `isIso_complexUnit_app` transports the invertibility at K-injective complexes to this comparison.

The module docstring also announces that a natural transformation on the derived category invertible at every K-injective complex is an isomorphism, and a recognition criterion for right derived functors by a candidate unit; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Injectives/KInjective/RightDerivedCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 6 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Injectives.isIso_natTrans_of_kInjective`, `Stacks.Injectives.rightDerived_of_kInjective_units`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
