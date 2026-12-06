# Hilbert–Samuel degree and support dimension

Module `StacksFrontier.RingTheory.HilbertSamuel.Dimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative Noetherian local ring with maximal ideal `𝔪` and `M` a finite `R`-module. `Module.hilbertSamuelDegree_eq_supportDim` identifies the degree of the polynomial eventually computing `length_R (M ⧸ 𝔪^(n+1) M)` with `dim Supp_R M`. The degree is cast from `WithBot ℕ` into `WithBot ℕ∞`, keeping the bottom value for the zero module; the equation thus also says that `dim Supp_R M` is finite.

`Stacks.HilbertSamuel.SupportDimension.solution` proves the claim by dévissage with prime quotients. For `R ⧸ 𝔭`, the `𝔪`-adic lengths are those for the maximal ideal of the quotient local ring, and its Hilbert–Samuel degree is its Krull dimension by the local dimension theorem. For a short exact sequence of finite modules the degree and support dimension of the middle term are each the maximum of the two outside terms.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00L8](https://stacks.math.columbia.edu/tag/00L8) | `hilbertSamuelDegree_eq_supportDim` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 16.2.1 | `exists_computingPoly` | special case |
| EGA | 0 16.2.3 | `hilbertSamuelDegree_eq_supportDim` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/HilbertSamuel/Dimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
