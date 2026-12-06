# Tensor-bifunctor totalization of single-degree complexes

Module `StacksFrontier.Homology.TensorComplex.SingleBifunctorTensorDegrees`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F : C₁ ⥤ C₂ ⥤ D` be a bifunctor between preadditive categories with zero objects, additive in each variable, and let M, N be placed in degrees a, b as single cochain complexes, with their total complex under `F` assumed to exist. `isZero_obj_obj_single_obj_X_X`: all bidegree terms other than (a, b) vanish. Hence `isZero_mapBifunctor_single_single_X`: the total complex is zero outside degree a + b, and `isIso_ιMapBifunctor_single_single`: the inclusion of the summand (a, b) in degree a + b is an isomorphism. `mapBifunctorSingleSingleXIso` identifies that term with F(M, N), and `mapBifunctorSingleSingleIso` assembles these degreewise isomorphisms into Tot(F(M[−a], N[−b])) ≅ F(M, N)[−a−b]. The module docstring also announces a description of this isomorphism on the summand (a, b), which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TensorComplex/SingleBifunctorTensorDegrees.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 5 are kept. The 3 left out are not needed by the results for which the extract is made: `HomologicalComplex.mapBifunctorSingleSingleIso_hom_f`, `HomologicalComplex.ι_mapBifunctorSingleSingleIso_hom_f`, `HomologicalComplex.ι_mapBifunctorSingleSingleIso_hom_f_assoc`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
