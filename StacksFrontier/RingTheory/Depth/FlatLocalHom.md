# Depth along a flat local homomorphism

Module `StacksFrontier.RingTheory.Depth.FlatLocalHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a local homomorphism R → S of Noetherian local rings, a finite R-module M and a finite S-module N flat over R, `Module.depth_tensorProduct_of_flat` says that depth_S(N ⊗_R M) = depth_R(M) + depth_S(N/𝔪_R N). All depths are taken along maximal ideals, and that of the fibre N/𝔪_R N over S. If M = 0 or N/𝔪_R N = 0, both sides are ∞. Otherwise the proof is a strong induction on the finite right-hand side: if the fibre has positive depth, divide N by an element of 𝔪_S regular on the fibre, which is regular on N with flat quotient; if only M has positive depth, divide M by an element of 𝔪_R regular on M; if both depths vanish, so does the depth of N ⊗_R M.

For N = S and M = R, `Module.depth_self_eq_depth_self_add_depth_quotient_map_maximalIdeal` gives depth(S) = depth(R) + depth_S(S/𝔪_R S) for a flat local homomorphism of local rings with S Noetherian. Noetherianity of R is not assumed: it follows by faithfully flat descent (`Stacks.Depth.FlatLocalFibreRing.isNoetherianRing_of_flat_of_isLocalHom`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0338](https://stacks.math.columbia.edu/tag/0338) | `depth_tensorProduct_of_flat` | The fibre `N/𝔪_R N` has its depth taken over `S` along `𝔪_S` rather than over `S/𝔪_R S`, which is the same value, and the tensor product is written with `N` on the left. |
| [0337](https://stacks.math.columbia.edu/tag/0337) | `depth_self_eq_depth_self_add_depth_quotient_map_maximalIdeal` | Stated for `Module.depth` along the maximal ideals (Tag 00LI), with the fibre ring spelled as the `S`-module `S ⧸ 𝔪_R S`, of the same depth as the local ring `S/𝔪_R S`, and with `IsNoetherianRing R` dropped, being a consequence of faithful flatness. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 16.4.2 | `exists_ne_zero_maximalIdeal_smul_eq_zero` | necessity, special case |
| EGA | 0 16.4.6 | `exists_ne_zero_maximalIdeal_smul_eq_zero` | (i) |
| EGA | 0 17.3.1.2 | `exists_ne_zero_maximalIdeal_smul_eq_zero` | special case |
| EGA | IV 21.1.10 | `exists_ne_zero_maximalIdeal_smul_eq_zero` | partial |
| EGA | IV 6.3.1 | `depth_tensorProduct_aux` | special case |
| EGA | IV 6.3.1 | `depth_tensorProduct_of_flat` |  |
| EGA | IV 6.3.4 | `depth_tensorProduct_of_flat` | more general |
| SGA | 2 III 2.11 | `depth_tensorProduct_of_flat` | special case |
| EGA | 0 6.5.2 | `isNoetherianRing_of_flat_of_isLocalHom` | special case |
| EGA | 0 6.6.2 | `isNoetherianRing_of_flat_of_isLocalHom` | special case |
| EGA | IV 6.3.1 | `depth_self_eq_depth_self_add_depth_quotient_map_maximalIdeal` | case M = R, N = S |
| SGA | 2 III 2.11 | `depth_self_eq_depth_self_add_depth_quotient_map_maximalIdeal` | M = A |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Depth/FlatLocalHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 12 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
