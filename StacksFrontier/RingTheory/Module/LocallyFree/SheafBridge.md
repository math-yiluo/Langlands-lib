# Finite local freeness and the associated sheaf on an affine scheme

Module `StacksFrontier.RingTheory.Module.LocallyFree.SheafBridge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R, `Module.IsFiniteLocallyFree` asks for a family fᵢ generating the unit ideal with each localization M_fᵢ finite free over R_fᵢ. The fixed-rank predicate `Module.IsFiniteLocallyFreeOfRank` specifies a basis indexed by Fin r on every such localization. For sheaves, the corresponding predicates ask for free restrictions on open neighborhoods, with finite local bases or a fixed rank.

On D(f), the comparison `bridge_N_iso` identifies the restriction of M̃ with the associated sheaf of M_f under D(f) ≅ Spec R_f. It uses the affine sections equivalence, with explicit compatibility of the scalar action. This transports free sheaves with the same index; `tilde_fixed_free_iff_basis` then uses full faithfulness of the associated-sheaf functor to recover a basis of the module. Shrink arbitrary trivializing neighborhoods to principal opens and use that they cover exactly when their defining elements generate the unit ideal. This gives `tilde_isFiniteLocallyFree_iff` and `tilde_isFiniteLocallyFreeOfRank_iff`. Finite local freeness alone allows different ranks on different opens.

The file also defines the sheaf predicate `AlgebraicGeometry.Scheme.Modules.IsLocallyFree` (no finiteness), but holds no comparison theorem for it: the module docstring's first statement, that `M̃` is locally free exactly when `M` is, and the module-side notion of local freeness are not in the file, and several docstrings name helper lemmas that the file does not contain. The main results take `M` in the universe of `R`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00NW](https://stacks.math.columbia.edu/tag/00NW) | `Module.IsFiniteLocallyFree` | (2) |
| [00NW](https://stacks.math.columbia.edu/tag/00NW) | `Module.IsFiniteLocallyFreeOfRank` | (3) |
| [05JM](https://stacks.math.columbia.edu/tag/05JM) | `tilde_isFiniteLocallyFree_iff` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.4.1 | `Module.IsFiniteLocallyFree` | affine case |
| EGA | II 6.5.1 | `Module.IsFiniteLocallyFree` | (I), special case |
| EGA | III 7.9.1 | `Module.IsFiniteLocallyFree` |  |
| EGA | IV 18.2.7 | `Module.IsFiniteLocallyFree` | partial |
| EGA | IV 21.5.3 | `Module.IsFiniteLocallyFree` | special case |
| SGA | 1 VIII 7.6 | `Module.IsFiniteLocallyFree` | affine module condition |
| SGA | 6 IV 2.1 | `Module.IsFiniteLocallyFree` | special case |
| EGA | 0 5.4.1 | `Module.IsFiniteLocallyFreeOfRank` | affine case, rank n |
| EGA | II 6.5.1 | `Module.IsFiniteLocallyFreeOfRank` | (I), special case |
| EGA | IV 18.2.7 | `Module.IsFiniteLocallyFreeOfRank` | partial |
| SGA | 4½ Arcata 1.4.2 | `Module.IsFiniteLocallyFreeOfRank` |  |
| SGA | 6 X 6.1 | `Module.IsFiniteLocallyFreeOfRank` | partial |
| EGA | 0 5.4.1 | `AlgebraicGeometry.Scheme.Modules.IsLocallyFree` |  |
| EGA | III 7.9.1 | `AlgebraicGeometry.Scheme.Modules.IsLocallyFree` |  |
| EGA | IV 2.1.12 | `AlgebraicGeometry.Scheme.Modules.IsLocallyFree` |  |
| EGA | IV 21.5.3 | `AlgebraicGeometry.Scheme.Modules.IsLocallyFree` | partial |
| SGA | 1 II 5.7 | `AlgebraicGeometry.Scheme.Modules.IsLocallyFree` |  |
| EGA | 0 5.4.1 | `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFree` |  |
| EGA | III 4.6.2 | `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFree` |  |
| EGA | III 7.9.1 | `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFree` |  |
| EGA | IV 21.13.3 | `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFree` |  |
| EGA | IV 21.5.3 | `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFree` | partial |
| SGA | 1 VIII 7.6 | `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFree` | partial |
| SGA | 3 V 4.2 | `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFree` |  |
| SGA | 3 VIB 13.5 | `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFree` |  |
| SGA | 6 II 2.2.1 | `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFree` | objects of Loclib(U) |
| SGA | 6 IV 2.1 | `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFree` | special case |
| SGA | 6 VIII 2.4 | `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFree` |  |
| EGA | 0 5.4.1 | `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFreeOfRank` |  |
| EGA | II 6.5.1 | `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFreeOfRank` | (I), special case |
| EGA | IV 21.13.3 | `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFreeOfRank` |  |
| SGA | 3 I 4.6.3.1 | `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFreeOfRank` | partial |
| SGA | 3 V 4.2 | `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFreeOfRank` |  |
| SGA | 3 VIB 13.5 | `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFreeOfRank` |  |
| SGA | 6 X 6.1 | `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFreeOfRank` | partial |
| SGA | 4 XIV 4.3 | `specBasicOpen` |  |
| EGA | I 1.3.6 | `bridge_N_gamma_g_eq` | partial |
| EGA | I 10.2.3 | `bridge_N_gamma_g_eq` | special case |
| EGA | I 9.3.3 | `bridge_N_gamma_Requiv` | special case |
| EGA | I 9.6.2 | `bridge_N_gamma_Requiv` | partial |
| EGA | II 3.2.1 | `bridge_N_gamma_Requiv` | special case |
| EGA | III 1.4.6 | `bridge_N_gamma_Requiv` | special case |
| EGA | I 9.3.3 | `bridge_N_gammaIso` | special case |
| EGA | II 3.2.1 | `bridge_N_gammaIso` | special case |
| EGA | III 1.4.6 | `bridge_N_gammaIso` | special case |
| EGA | I 1.3.6 | `bridge_N_iso` |  |
| EGA | I 9.6.2 | `bridge_N_iso` | partial |
| SGA | 4 IV 13.4 | `restrictFunctor_obj_free_iso` | special case |
| EGA | III 7.9.1 | `tilde_isFiniteLocallyFree_iff` | M proj f.t. <=> M~ l.f. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Module/LocallyFree/SheafBridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 62 declarations of the source file 51 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 49 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 5 others belong to declarations left out.
