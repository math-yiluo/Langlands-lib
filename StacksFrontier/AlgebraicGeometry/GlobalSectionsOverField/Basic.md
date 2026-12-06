# Finite-dimensional global sections over a field

Module `StacksFrontier.AlgebraicGeometry.GlobalSectionsOverField.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let k be a field, `f : X → Spec k` proper, and F a coherent `𝒪_X`-module. `AlgebraicGeometry.finiteDimensional_globalSectionsOverField` gives finite dimensionality over k of `Γ(X, F)` for the scalars induced by f. The proof uses finite dimensionality of coherent cohomology for a proper morphism to the field (`finiteDimensional_cohomologyOverField_of_isProper`) in degree zero, then transports it along the k-linear isomorphism `cohomologyOverFieldZeroIso` of degree-zero cohomology with global sections. The induced linear maps on global sections and the statements on the dimension of their kernels, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GlobalSectionsOverField/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.finrank_ker_globalSectionsOverFieldMap_add`, `AlgebraicGeometry.globalSectionsOverFieldMap`, `AlgebraicGeometry.globalSectionsOverFieldMap_apply`, `AlgebraicGeometry.le_finrank_ker_globalSectionsOverFieldMap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
