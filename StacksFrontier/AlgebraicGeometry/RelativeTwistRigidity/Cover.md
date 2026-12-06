# Principal neighborhoods and clearing denominators of restricted graded sections

Module `StacksFrontier.AlgebraicGeometry.RelativeTwistRigidity.Cover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For affine opens U ⊆ V of a scheme S, `innerBasicSections` consists of the restrictions to U of the functions f ∈ Γ(S, V) whose basic opens D(f) lie in U. They span the unit ideal of Γ(S, U) (`span_innerBasicSections`), because the basic opens of V inside U cover U. Hence, for a sheaf of graded algebras A on S, `exists_basicOpen_strHom_notMem` finds such an f whose restriction, as a degree-zero element of the graded ring of sections over U, lies outside a prescribed point of Proj Γ(U, A): otherwise the preimage of that prime in Γ(S, U) would contain the unit ideal.

`exists_pow_smul_eq_resPiece` lifts a degree-k section y over U to V after multiplication by a power of the restriction of f. On the affine V, a power of f times the restriction of y to D(f) is the restriction of a section a over V; on the affine U, the difference between that multiple of y and the restriction of a vanishes on D(f), so a further power of f kills it. `exists_pow_mul_eq_res` restates this in the graded section rings, as multiplication by the degree-zero image of a power of f. No degreewise surjectivity of restriction from V to U is claimed.

`presheaf_map_map` and `resPiece_comp` are the functoriality of restriction used in the proof, and `res_apply` says that `A.res h` acts as `A.resRingHom h`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeTwistRigidity/Cover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
