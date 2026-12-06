# Flat tensor comparison for Hom and Ext

Module `StacksFrontier.Homology.PseudoCoherent.HomFlat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring `R`, `canonicalExtTensorComparison` (for `R` small in the module universe) takes `Extⁱ_R(M, N) ⊗_R L` to `Extⁱ_R(M, N ⊗_R L)`; on a pure tensor `e ⊗ ℓ` it postcomposes `e` with `n ↦ n ⊗ ℓ` (`tensorElementHom`, `canonicalExtTensorComparison_tmul`). For flat `L`, `canonicalExtTensorComparison_bijective` gives bijectivity of the ordinary Hom comparison if `M` is finitely presented, and of the Ext comparison, computed on the universe lifts of `M`, `N`, `L` to a common universe, when `M` is `(-d)`-pseudo-coherent and `i < d`. The Hom statement follows from a finite presentation by the five lemma; the Ext statement by induction along a resolution with finite free terms, using the long exact sequences of the syzygy short exact sequences. If `R` is not small in the universe of `M`, pseudo-coherence from a negative degree forces `M` to vanish.

For a flat commutative `R`-algebra `S`, `baseChange_ext_bijective_of_pseudoCoherent` constructs an additive comparison `β` from `Extⁱ_R(M, N) ⊗_R S` to `Extⁱ_S(S ⊗_R M, S ⊗_R N)`, all modules lifted to a common universe. It is the unique map whose composite with restriction of scalars followed by pullback along `m ↦ 1 ⊗ m` is the Ext–tensor comparison followed by `n ⊗ s ↦ s ⊗ n`; in degree zero, through `uliftExtLinearEquiv₀`, it is the Hom base-change map `homBaseChangeComparison`. The theorem gives `S`-linearity on pure tensors and bijectivity in degree zero for finitely presented `M`, for `i < d` when `M` is `(-d)`-pseudo-coherent, and in every degree when `R` is Noetherian and `M` finite. The proof uses the flat extension/restriction Ext comparison together with the results above. The pseudo-coherence bound is strict, `i < d`.

The module docstring also announces a separate Noetherian bijectivity theorem for `canonicalExtTensorComparison`, which is not in the file; the Noetherian case appears only inside the base-change theorem.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [087Q](https://stacks.math.columbia.edu/tag/087Q) | `canonicalExtTensorComparison_bijective` |  |
| [087R](https://stacks.math.columbia.edu/tag/087R) | `baseChange_ext_bijective_of_pseudoCoherent` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 1.1.2 | `ext_precomp_extClass_exact` | special case |
| EGA | 0 6.2.2 | `canonicalExtTensorComparison_bijective` |  |
| SGA | 4 V 8.2.10 | `canonicalExtTensorComparison_bijective` | modules over a ring |
| SGA | 6 I 3.7 | `canonicalExtTensorComparison_bijective` | affine case, modules |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/HomFlat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 28 are kept. The 1 left out are not needed by the results for which the extract is made: `StacksDraft.PseudoCoherence.canonicalExtTensorComparison_bijective_of_noetherian`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
