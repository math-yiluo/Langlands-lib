# Tensor symmetry and K-flatness on either side

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.TensorSymmetry`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of commutative rings on a site, with weak sheafification of abelian groups and the local-bijection condition, the rings and module sections in one universe. The symmetry of the tensor product of modules over a commutative ring gives a braiding for sectionwise tensor of module presheaves (`presheafOfModulesMonoidal`, `presheafOfModulesBraided`), and `presheafTensorBraiding` identifies the sectionwise tensor bifunctor with its flip. Whiskering with forgetting to presheaves and sheafification gives `sheafTensorBraiding`, the same for the sheaf tensor `sheafTensor`. The instance `hasMapBifunctor_sheafTensor_flip` supplies the totals of the flipped bifunctor from those of the original one.

Assuming binary biproducts, additivity of the sheaf tensor in each variable and the totals, `tensorComplexFlipIso` gives `Tot(K ⊗ L) ≅ Tot(L ⊗ K)`, carrying bidegree (p,q) to (q,p) by the braiding with the Koszul sign `(-1)^(p*q)`; it combines Mathlib's signed flip of total complexes with transport along `sheafTensorBraiding`.

Consequently, `IsKFlat.acyclic_tensor_left`: if K is K-flat (acyclicity of `Tot(F ⊗ K)` for acyclic F) then `Tot(K ⊗ F)` is acyclic for every acyclic F, by carrying acyclicity across `tensorComplexFlipIso`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/TensorSymmetry.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
