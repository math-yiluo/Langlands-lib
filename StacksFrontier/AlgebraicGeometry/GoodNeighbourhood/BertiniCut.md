# A Bertini cut of the smooth locus of a closed subscheme

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.BertiniCut`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `p : X ⟶ Spec k` and an invertible module `L`, `CutGood p n T r v` says that wherever `T` is smooth of relative dimension `r + 1` and a section `v` of the integer tensor power `L^(⊗n)` vanishes, the scheme-theoretic intersection `T ∩ V(v)` is smooth of relative dimension `r` at that point. The abbreviation `vsec` forgets the vanishing condition on a member of the linear system.

The theorem `exists_cutGood` assumes `k` algebraically closed and `p` proper. The prescribed subscheme `Z = V(I)` is supported at most at one specified closed point `c`. The linear system of sections vanishing on `Z` generates off `Z`, and its projective map off `Z` is assumed to be an immersion for every basis indexed by `Fin (N + 1)`. The complete system is separately assumed immersive for a supplied generating basis. If `c ∈ Z`, the space of sections of `L⊗ⁿ` on `Z` has dimension at most `r + 1`. Under these hypotheses, `CutGood` holds for a general member of the vanishing system, in the sense of `GeneralIn`.

The proof applies Bertini on the good locus of `T` away from `Z`. At the possible point over `c`, it excludes the kernel of first-jet evaluation on the vanishing system. It also excludes the proper subspaces of sections vanishing at generic points of the good locus outside `Z`. None of those generic points can equal the closed point over `c`, by `not_isClosed_singleton_of_mem_genericPoints` for a Noetherian scheme smooth of positive relative dimension over a field. Combining these exclusions gives a smooth cut of the required relative dimension. The theorem assumes the generation and immersion conditions rather than deriving them for large `n`.

The jet estimate `exists_ne_top_germ_notMem_maximalSqSmul` applies to a smooth family of divisors over an algebraically closed field with immersive generating basis. At a closed point of local topological Krull dimension `m`, for a linear map `T : V → M` with finite-dimensional target of dimension ≤ `m`, it gives a proper subspace of `ker T` outside which the section germ does not lie in `𝔪²Lₓ`. This subspace is the kernel of a nonzero jet evaluation; it need not itself have codimension one. The variant with suffix `_pullbackAlong` gives the estimate after an immersion whose source is smooth over the field.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XI 2.1 | `exists_cutGood` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/BertiniCut.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
