# Pullback as a monoidal functor for the tensor product sheaf

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackSheafTensorMonoidal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f : X → Y of ringed spaces, use the monoidal structures on module sheaves whose tensor is the tensor product sheaf and whose unit is the structure module (`SheafOfModules.monoidalCategorySheafTensor`, named locally as `monoidalSheafTensor`). All rings, spaces, and modules are in one universe. The map `Stacks.PullbackSheafTensor.sheafTensorComparison` is the canonical f*(A ⊗ B) → f*A ⊗ f*B, and `sheafTensorComparisonIso` uses its invertibility, the instance `isIso_sheafTensorComparison`. The isomorphism `sheafTensorUnitIso` is f*𝒪_Y ≅ 𝒪_X.

The theorems `sheafTensorComparison_naturality_left` and `sheafTensorComparison_naturality_right` specialize naturality of the tensor comparison to a map in one factor. The equation `sheafTensorComparison_associator` transports the associativity coherence proved for the strict structure `Stacks.PullbackGradedAlgebra.monoidalCategory`: the two structures have the same tensor objects and associators, and `sheafTensorComparison_whiskerLeft_eq_strict` and `sheafTensorComparison_whiskerRight_eq_strict` identify the whiskered comparisons. The two equations `sheafTensorComparison_leftUnitor` and `sheafTensorComparison_rightUnitor` transport the unit equations using the unit comparison.

These isomorphisms and equations give `coreMonoidal` and `monoidal`. The displayed comparison maps are oriented in the oplax direction; the lax structure maps are their inverses. The construction is a named monoidal structure on the functor, not a global instance. The module docstring also lists two lemmas computing the structure maps of `monoidal`; they are not in the file.

References: [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA) and [Tag 01CD](https://stacks.math.columbia.edu/tag/01CD).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackSheafTensorMonoidal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 17 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.PullbackSheafTensor.delta_monoidal`, `Stacks.PullbackSheafTensor.epsilon_monoidal`, `Stacks.PullbackSheafTensor.sheafTensorComparison_eq_strict`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
