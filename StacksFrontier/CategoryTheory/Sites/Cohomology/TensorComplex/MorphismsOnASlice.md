# Maps out of restricted total tensor terms

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.TensorComplex.MorphismsOnASlice`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

At total degree c, restriction of the tensor complex to the slice over U is the coproduct of the restricted sheaf tensor terms of bidegree (t,r) with t+r=c. The construction `tensorComplexOverDesc` gives maps from this term by specifying the maps on the summands, with its universal property `ι_tensorComplexOverDesc` and `tensorComplexOver_hom_ext`. The construction `tensorComplexOverMk` additionally uses the sheafification property of the tensor terms so that the component data can be given on the underlying presheaf tensors.

The formula `tensorComplexOverMk_section` reads off the resulting map on the restricted pure tensors `tensorComplexOverSection`, and `tensorComplexOverSection_hom_ext` shows that their values determine a map. This uses preservation of the relevant coproducts by restriction (`preservesColimit_overFunctor_tensorBicomplex`) and the general lemmas `GradedObject.descMapObjOfPreserves`, `ι_descMapObjOfPreserves` and `mapObj_ext_of_preserves` for a functor preserving the coproduct of a summand family. Throughout, the ringed site has weak `AddCommGrpCat` sheafification with `WEqualsLocallyBijective`, the sheaf tensor is additive in each variable, and the total complexes exist.

The module docstring cites `sheafTensor_eq_sheafifyModules`, the identification of the sheaf tensor with the sheafified objectwise tensor; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/MorphismsOnASlice.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 15 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.sheafTensor_eq_sheafifyModules`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
