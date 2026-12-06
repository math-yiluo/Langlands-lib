# Upper stupid truncations and their inclusions

Module `StacksFrontier.Algebra.Homology.StupidTruncation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an embedding `e` of complex shapes with `e.IsTruncGE`, `mono_ιStupidTrunc` shows that the inclusion `HomologicalComplex.stacksιStupidTrunc K e` of the stupid truncation, defined in an imported file, is a monomorphism, for a category with zero morphisms and a zero object. If a complex `L` is strictly supported on the embedded degrees, `liftStupidTrunc` factors a map from `L` through the truncation whenever `e.IsRelIff`; `liftStupidTrunc_ι` proves the factorization under `e.IsTruncGE`. The lift is constructed by restriction and extension, using zero source terms off the embedded degrees.

For cochain complexes `K` indexed by ℤ, the inclusion `σ^{≥a}K ⟶ K` is the identification `stupidTruncGEXIso` of the terms in degrees at least `a` (`ιStupidTruncGE_f`). For `a ≤ b`, `stupidTruncGEMapLE` gives `σ^{≥b}K ⟶ σ^{≥a}K` compatible with these inclusions. Monic cancellation gives functoriality for `stupidTruncTower : ℤ ⥤ CochainComplex C ℤ`, with value `σ^{≥-i}K` at `i`. In an abelian category the inclusion induces an isomorphism on `Hⁱ` if `i > a` (`isIso_homologyMap_ιStupidTruncGE`), since all three terms used to compute `Hⁱ` are retained (`isIso_homologyMap_of_isIso_f_prev_next`). Degree `a` is not asserted.

The module docstring also announces the short exact sequence `0 ⟶ σ^{≥p+1}K ⟶ σ^{≥p}K ⟶ (single p).obj (Kᵖ) ⟶ 0`; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/StupidTruncation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 11 are kept. The 6 left out are not needed by the results for which the extract is made: `StacksDraft.StupidTruncation.isZero_stupidTruncGE_X`, `StacksDraft.StupidTruncation.stupidTruncGEMapLE_f`, `StacksDraft.StupidTruncation.stupidTruncGEShortComplex`, `StacksDraft.StupidTruncation.stupidTruncGEShortComplex_shortExact`, `StacksDraft.StupidTruncation.stupidTruncGEπ`, `StacksDraft.StupidTruncation.stupidTruncGEπ_f`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
