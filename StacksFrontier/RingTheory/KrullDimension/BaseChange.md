# Dimension under extension of the ground field

Module `StacksFrontier.RingTheory.KrullDimension.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let k be a field, S a finite-type k-algebra, K/k a field extension and T the base change of S to K, given as a pushout square `Algebra.IsPushout k K S T`.

- `Algebra.IsPushout.ringKrullDim_eq` (from `Stacks.KrullDimension.FieldBaseChange.solution`) proves dim S = dim T, including the zero algebra, where both dimensions are ⊥. For nonzero S, Noether normalization gives a finite injective map k[Y₁, …, Y_r] → S with r = dim S. Its base change K[Y₁, …, Y_r] → T is again integral, and injective because K[Y₁, …, Y_r] is flat over k[Y₁, …, Y_r]; so dim T = r by invariance of dimension along injective integral maps. The private lemma doing this needs only K flat over k and the normalization, not S of finite type.
- `Algebra.IsPushout.localKrullDim_comap_eq` (from `Stacks.KrullDimension.LocalBaseChange.solution`) equates the local dimension of Spec T at a point x_K with that of Spec S at its image under `PrimeSpectrum.comap (algebraMap S T)`. The proof presents S as a quotient of k[x₁, …, x_n] and base changes the presentation. The two vertical maps are flat with the same fibre rings, so their going-down height formulas agree; combined with the formula relating local dimension and height along each quotient map (Tag 00P2) and the constant local dimension of a polynomial ring, they give the equality after cancelling a finite height.
- `Stacks.KrullDimension.LocalBaseChange.add_right_cancel_coe`: cancellation of a finite summand in `WithBot ℕ∞`.

Using `Algebra.IsPushout` lets any compatible presentation of the scalar extension serve as T. The local dimension is `TopologicalSpace.localKrullDim`, the infimum of the dimensions of open neighbourhoods (Tag 0055, part (4)); the statement compares these, not heights of points.

The last two module docstrings of the file announce the fibre-dimension statement of Tag 0CWE and its lemmas; none of them is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00P3](https://stacks.math.columbia.edu/tag/00P3) | `Algebra.IsPushout.ringKrullDim_eq` | The base change `K ⊗_k S` is an arbitrary pushout square of `k`-algebras `Algebra.IsPushout k K S T`; the source's literal form is `inferInstance` once `Algebra.TensorProduct.rightAlgebra` is a local instance. See the module docstring. |
| [00P4](https://stacks.math.columbia.edu/tag/00P4) | `localKrullDim_comap_eq` | `dim_x X` is `TopologicalSpace.localKrullDim`, Definition 0055 (4), as in the siblings 00P1 and 00P2; the base change `K ⊗_k S` is an arbitrary pushout square of `k`-algebras `Algebra.IsPushout k K S T`, as in the sibling 00P3; and `q_K` lying over `q` is expressed by taking `x = PrimeSpectrum.comap (algebraMap S T) xK`. See the module docstring. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/KrullDimension/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 14 are kept. The 7 left out are not needed by the results for which the extract is made: `Algebra.IsPushout.height_fiber_add_height_eq_and_add_trdeg_eq`, `Stacks.KrullDimension.FibreHeight.exists_liesOver_height_map_quotient_eq_zero`, `Stacks.KrullDimension.FibreHeight.faithfullyFlat_of_isPushout`, `Stacks.KrullDimension.FibreHeight.finiteType_of_isPushout`, `Stacks.KrullDimension.FibreHeight.height_add_trdeg_residueField_eq`, `Stacks.KrullDimension.FibreHeight.height_map_quotient_eq_zero_of_mem_minimalPrimes`, `Stacks.KrullDimension.FibreHeight.solution`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
