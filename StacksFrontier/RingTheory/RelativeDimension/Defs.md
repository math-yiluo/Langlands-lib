# Relative dimension of an algebra and at a prime

Module `StacksFrontier.RingTheory.RelativeDimension.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative R-algebra S and a prime q of S, `Algebra.relativeDimensionAt` takes the topological fibre of Spec S → Spec R over the contraction of q and computes its dimension at q. This is the infimum of the Krull dimensions of q's open neighbourhoods in the fibre, using `stacksTopologicalKrullDimAt`. The topological fibre is homeomorphic to the spectrum of the residue-field tensor product.

`Algebra.relativeDimension` is the supremum of these values over all primes of S. Neither definition assumes finite type. Values lie in `WithBot ℕ∞`; at a prime the dimension is at least zero, while the empty spectrum gives bottom for the global supremum.

Stacks Project Tag 0055 (4) gives the dimension at a point.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00QD](https://stacks.math.columbia.edu/tag/00QD) | `relativeDimensionAt` | The fibre `Spec (S ⊗_R κ(𝔭))` is the homeomorphic subspace `comap (algebraMap R S) ⁻¹' {𝔭}` of `Spec S`, in which the source's point `q̄` is `𝔮` itself, and `𝔭 = R ∩ 𝔮` is not an argument; `dim_q̄` is `topologicalKrullDimAt`. The source's finite type hypothesis is unused by the definition and is left to the lemmas. See the module docstring. |
| [00QD](https://stacks.math.columbia.edu/tag/00QD) | `relativeDimension` | The supremum of `Algebra.relativeDimensionAt R 𝔮` over all primes `𝔮` of `S`, indexed by `Spec S`. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 17.10.1 | `relativeDimensionAt` | affine case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/RelativeDimension/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
