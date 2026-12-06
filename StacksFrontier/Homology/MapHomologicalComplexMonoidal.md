# A monoidal functor on homological complexes

Module `StacksFrontier.Homology.MapHomologicalComplexMonoidal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `C`, `D` be monoidal preadditive categories with zero objects whose tensor products are additive in each variable and satisfy the conditions under which `HomologicalComplex C c` and `HomologicalComplex D c` carry the total tensor product (`c` a complex shape with `c.TensorSigns`, carried as instance hypotheses). Let `F : C ⥤ D` be additive and monoidal and preserve the coproducts indexed by the antidiagonals `{(p, q) : p + q = n}`.

- `mapHomologicalComplexTensorator F K₁ K₂ : F K₁ ⊗ F K₂ ≅ F (K₁ ⊗ K₂)`, from `Functor.mapBifunctorTotalIso` applied to the degreewise comparison `mapHomologicalComplexTensorComparison`; on the summand `F K₁^p ⊗ F K₂^q` it is `μ F` followed by `F` of the summand inclusion (`ι_mapHomologicalComplexTensorator_hom`).
- `mapHomologicalComplexSingleIso`: an additive functor commutes with the single-degree complex functor; with `ε F` it gives the unit comparison `mapHomologicalComplexUnitIso`.
- `mapHomologicalComplexTensorator_associativity`, `mapHomologicalComplexTensorator_left_unitality`, `mapHomologicalComplexTensorator_right_unitality`: the coherence axioms, which give `mapHomologicalComplexCoreMonoidal` and the instance `mapHomologicalComplexMonoidal`: `F.mapHomologicalComplex c` is a monoidal functor.

The axioms are checked on the summands of their source, a total complex in `D`; there each becomes the corresponding axiom for `F` together with naturality of `μ F`. The lemmas in `HomologicalComplex.Monoidal` (`associator_hom_f`, `ι_associator_hom`, `ι_leftUnitor_hom`, `ι_rightUnitor_hom` and the whiskering formulas) describe the monoidal structure of complexes on these summands.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/MapHomologicalComplexMonoidal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 39 declarations of the source file 38 are kept. The 1 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.mapHomologicalComplexSingleIso_hom_f_self`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
