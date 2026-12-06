# Depth under semilinear equivalence

Module `StacksFrontier.RingTheory.Depth.SemilinearEquiv`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let e : A ≃+* B be an isomorphism of commutative rings, I an ideal of A, and φ : M ≃+ N an additive isomorphism from an A-module M to a B-module N with φ(a • m) = e(a) • φ(m). `Module.depth_eq_of_semilinearEquiv` says that the I-depth of M over A equals the e(I)-depth of N over B (`Module.stacksDepth`).

`Module.smul_top_mem_of_semilinearEquiv` shows that φ carries IM into e(I)N, so `Module.smul_top_eq_top_of_semilinearEquiv` gives e(I)N = N when IM = M. `Module.isRegular_iff_of_semilinearEquiv` says that a list rs is M-regular exactly when its image under e is N-regular. Together they give the inequality `Module.depth_le_of_semilinearEquiv`; applying it to e⁻¹ and φ⁻¹, and using that e⁻¹ carries e(I) back to I, gives the reverse inequality.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Depth/SemilinearEquiv.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
