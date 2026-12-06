# Elementary quasi-isomorphic replacement in one degree

Module `StacksFrontier.Algebra.Homology.DerivedCategory.BoundedCohomologicalDimension.Resolution.Coresolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In an abelian category, let K be a cochain complex and ι : Kⁿ ⟶ M a monomorphism. `Stacks.BoundedCohomologicalDimension.elemReplBuild` packages the elementary replacement K′. It has term M in degree n, the cokernel of (ι,dⁿ) : Kⁿ ⟶ M ⊕ Kⁿ⁺¹ in degree n+1, and the original terms elsewhere. The cokernel sequence in degree n+1 is short exact. `elemReplBuild_quasiIso` proves that the comparison K ⟶ K′ is a quasi-isomorphism: its cokernel complex is acyclic, so the homology long exact sequence makes the comparison an isomorphism on homology.

## Dimension bounds

Under `BoundedCohomologicalDimension` for d, `elementary_replacement'` chooses M of d-value zero, which gives a quasi-isomorphism K ⟶ K′ with d(K′ⁿ) = 0. It bounds d(K′ⁿ⁺¹) by max(d(Kⁿ)−1,d(Kⁿ⁺¹)); all other degrees outside n and n+1 keep their original objects and the comparison maps there are the identities transported along the equalities. The bound follows from the defining short exact sequence and the biproduct inequality for d.

`ce_fiber_finite` says that for each m, only finitely many q ≤ m with `d (K.X q)` finite can satisfy m ≤ q + `d (K.X q)`, if `TendsToNegInfty` holds. The growth bound at m−1 places all such q in a finite integer interval. The module docstring also announces an unprimed `elementary_replacement`, coresolutions and finite windows of replacements; those are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/BoundedCohomologicalDimension/Resolution/Coresolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 54 declarations of the source file 5 are kept. The 49 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
