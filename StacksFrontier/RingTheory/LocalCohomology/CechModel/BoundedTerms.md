# Maps into bounded complexes from termwise orthogonality

Module `StacksFrontier.RingTheory.LocalCohomology.CechModel.BoundedTerms`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let C be an abelian category with a derived category; names are in the namespace `Stacks.LocalCohomology`. "Bounded" means that the terms Kⁱ of a cochain complex K vanish outside a range a ≤ i < a + m.

- `bottomProjection K a h`: for K with Kⁱ = 0 for i < a, the map from K to the complex with Kᵃ in degree a; it is an isomorphism in degree a (`isIso_bottomProjection_f`).
- For any π : K → N[−n] (N placed in degree n) invertible in degree n: π is an epimorphism (`epi_of_isIso_f_toSingle`), its kernel forms a short exact sequence (`toSingleKernelShortComplex`, `toSingleKernelShortComplex_shortExact`), and the kernel is zero in degree n (`isZero_kernel_toSingle_X_self`) and agrees with K in the other degrees (`isIso_kernel_ι_toSingle_f`).

`prop_Q_obj_of_bounded_terms`: a property of objects of D(C) that contains zero, is closed under isomorphisms and under extensions in distinguished triangles holds for a bounded K if it holds for every term Kⁱ placed in every degree. The proof peels off the bottom term by the short exact sequence above and inducts on m. For the right orthogonal of an object W this gives `subsingleton_hom_Q_obj_of_bounded_terms` and `subsingleton_hom_Q_obj_shift_of_bounded_terms`: if no term in any placement receives a nonzero map from W, neither do K and its shifts.

`bijective_comp_toSingle`: for bounded K and π : K → N[−n] invertible in degree n, if W maps nontrivially to no term Kⁱ with i ≠ n in any placement, then composition with π is a bijection from the morphisms W → K to the morphisms W → N[−n] in D(C). The kernel of π and its shift then receive no nonzero map from W, and the Hom sequence of the triangle of the short exact sequence gives the bijection. The hypotheses concern the terms of K, not its cohomology. The module docstring cites Stacks Tag 0A6R.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/CechModel/BoundedTerms.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
