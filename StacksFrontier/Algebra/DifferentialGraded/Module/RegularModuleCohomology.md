# Regular module cohomology as derived morphisms

Module `StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleCohomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a DG algebra over a commutative ring R, with R and A in one universe, viewed as its right regular module, and let D(A) be the localization of K(A) at `quasiIsomorphisms'`. For each k ∈ ℤ, `DifferentialGradedModule.cohomologyEquivDerivedHom` gives a bijection Hᵏ(A) ≃ Hom_D(A)(A, A[k]), sending the class of a cocycle a ∈ Aᵏ to the image of the DG map x ↦ ax (`regularCocycleHom`). It is built from the bijections `cohomologyToHomotopyCategory_bijective` (into Hom_K(A)(A, A[k])) and `cohomologyToDerivedCategory_bijective`.

`regularHomogeneousMul` is left multiplication by a homogeneous element of degree k, and every degree-k homogeneous right A-linear endomorphism is left multiplication by its value `regularValueAtOne` at 1 (`regularHomogeneousMul_regularValueAtOne`). Under this correspondence, the Hom differential agrees with the differential of A, by the graded Leibniz rule. Thus equality of homotopy classes is exactly equality modulo boundaries (`toHomotopyCategory_map_regularCocycleHom_eq_iff`), and every map to the shift is represented by such a cocycle; this proves `cohomologyToHomotopyCategory_bijective`. The regular module is left orthogonal to acyclics (`leftOrthogonal_acyclic_toHomotopyCategory_regularModule`, Tag 09K1), so localization preserves its Hom sets (`quasiIsomorphismsQ_map_bijective_regularModule`). The triangulated structure on K(A) is the one of admissible short exact sequences, `instPretriangulatedHomotopyCategory'`. The comparison is packaged as a bijection, not a graded-ring identification.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/RegularModuleCohomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 20 are kept. The 2 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.regularHomogeneousMul_val_one`, `DifferentialGradedModule.regularValueAtOne_regularHomogeneousMul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
