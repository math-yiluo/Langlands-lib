# Free maps and residue-field tests for a dévissage step

Module `StacksFrontier.RingTheory.Flat.CompleteDevissageStep`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite module `N` over a commutative ring `S` and a prime `p`, `Module.freeMapAtResidueField` chooses a map `α : Sʳ → N` that becomes bijective over `κ(p)`, by taking images in the fibre that form a basis and lifting them. `Module.localized_surjective_of_residue_surjective` promotes surjectivity of a map into `N` over `κ(p)` to surjectivity at `p`: the finite cokernel has zero fibre, so its localization at `p` is zero.

For `R` local with maximal ideal `𝔪` and `S` an `R`-algebra, `Algebra.closedFiberIdeal R S` is `𝔪S`. If `p = 𝔪S` is prime, `S` is projective and flat over `R`, and `s ∉ p`, `Module.mul_injective_of_notMem_closedFiber` shows that multiplication by `s` is injective on `S`, by a universal-injectivity criterion for projective modules over a local ring applied to its injective reduction modulo `𝔪`. `Module.mem_smul_top_of_tmul_zero`: an element of `Sʳ` that vanishes in `κ(p) ⊗[S] Sʳ` has all coordinates in `p`. With this, `Module.mapQ_injective_of_residue_injective` turns injectivity of `α` over `κ(p)`, for `p = 𝔪S` and a prime `q ⊇ p`, into injectivity of `Sʳ/𝔪Sʳ → N_q/𝔪N_q`. `Module.injective_of_universallyInjective` records that a universally injective map is injective. Separately, `Algebra.isGeometricallyIntegral_tensorProduct_residueField` reads geometric integrality of `Spec S → Spec R` as geometric integrality of each fibre algebra `S ⊗[R] κ(p)`. See [Stacks 05I3](https://stacks.math.columbia.edu/tag/05I3).

The module docstring also announces `Algebra.closedFiberIdeal_isPrime` and the equivalence `Module.flat_localizedModule_tfae_of_projective` of Tag 05I3, which are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05I3](https://stacks.math.columbia.edu/tag/05I3) | `Module.freeMapAtResidueField` | construction of the free map |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/CompleteDevissageStep.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 8 are kept. The 2 left out are not needed by the results for which the extract is made: `Algebra.closedFiberIdeal_isPrime`, `Module.flat_localizedModule_tfae_of_projective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
