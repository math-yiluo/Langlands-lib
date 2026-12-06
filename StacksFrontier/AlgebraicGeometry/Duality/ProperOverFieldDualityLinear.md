# Scalar linearity of degree-zero duality

Module `StacksFrontier.AlgebraicGeometry.Duality.ProperOverFieldDualityLinear`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X over Spec A, the structure morphism gives an A-linear structure on sheaves of modules (`Scheme.Modules.linearOverBase`). Global sections over the base are A-linear for it (`globalSectionsOver_linear_linearOverBase`), and the instance `derivedGlobalSectionsOver_linear` makes their total right derived functor A-linear whenever global sections are, with no exactness assumption.

For a quasi-compact quasi-separated f : X → Spec k with k a field, the results take the k-linear structures `[Linear k X.Modules]` and `[Functor.Linear k (globalSectionsOver f)]` as typeclass arguments. `dualityAddEquivZero_smul` proves that the degree-zero additive duality commutes with scalars: naturality moves the scalar endomorphism of K to hypercohomology, where linearity identifies it with the same scalar endomorphism (`derivedCohomologyOverField_map_smul_id`). Hence `dualityLinearEquivZero` is a k-linear equivalence from the maps K → f^×𝒪_{Spec k} to the k-linear maps H^0(X, K) → k. `derivedCohomologyOverFieldDualLinearEquiv` is a k-linear comparison between the duals of the hypercohomology of a single sheaf in degree zero and of its ordinary cohomology in the same nonnegative degree. The all-degree Ext duality that the module docstring announces is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/ProperOverFieldDualityLinear.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 8 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Duality.extDualityAddEquiv_smul`, `Stacks.Duality.extDualityLinearEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
