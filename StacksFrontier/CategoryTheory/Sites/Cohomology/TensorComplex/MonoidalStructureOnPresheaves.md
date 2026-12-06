# Pointwise tensor of module presheaves

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.TensorComplex.MonoidalStructureOnPresheaves`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The module presheaves indexed by the underlying ring presheaf `ringSheaf X.O` of a ringed site `X` admit a pointwise tensor product, because its section rings are commutative: `ringSheafSectionsCommRing` gives them the commutative ring structure of the sections of `X.O`, and `presheafOfModulesMonoidalCategory` is the pointwise monoidal structure over it. The tensor bifunctor preserves zero morphisms (`curriedTensorPreservesZeroMorphisms`), and so does tensoring with a fixed presheaf A on the left (`curriedTensorObjPreservesZeroMorphisms`), which is moreover additive (`curriedTensorObjAdditive`). These are checked on pure tensors of the section modules. All five are local instances, switched on by consumers with `attribute [local instance]`.

The module docstring announces six instances, including additivity of the tensor bifunctor itself; that one is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/MonoidalStructureOnPresheaves.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.curriedTensorAdditive`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
