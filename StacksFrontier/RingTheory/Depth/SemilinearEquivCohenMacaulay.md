# Transporting the maximal Cohen–Macaulay property

Module `StacksFrontier.RingTheory.Depth.SemilinearEquivCohenMacaulay`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A and B be commutative local rings, e : A ≃+* B a ring isomorphism, and f : M ≃+ N an additive isomorphism from an A-module M to a B-module N with f(a • m) = e(a) • f(m). `Module.depth_maximalIdeal_eq_of_semilinearEquiv` says that the depth of M along the maximal ideal of A equals the depth of N along the maximal ideal of B: it applies `Module.depth_eq_of_semilinearEquiv` and uses that e carries the maximal ideal onto the maximal ideal. `Module.isMaximalCohenMacaulay_of_semilinearEquiv` transports maximal Cohen–Macaulayness (depth along the maximal ideal equal to dim A, Tag 00NF) from M to N, the depth by the previous result and the Krull dimension by `ringKrullDim_eq_of_ringEquiv`. `Module.symm_smul_of_semilinearEquiv` says that f⁻¹ is semilinear over e⁻¹.

`Module.min_supportDim_le_depth_of_isMaximalCohenMacaulay` says that for a maximal Cohen–Macaulay module M over a local ring A and every natural number k, min(k, dim Supp M) ≤ depth M, because dim Supp M ≤ dim A = depth M.

The module docstring also lists a matching of the conditions IM = M and (IB)N = N, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Depth/SemilinearEquivCohenMacaulay.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `Module.ideal_map_map_symm`, `Module.smul_top_eq_top_congr_of_semilinearEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
