# Cotangent dimensions at a closed point

Module `StacksFrontier.RingTheory.Smooth.CotangentAtMaximalIdeal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

At a maximal ideal 𝔪 of a finite type algebra S over an algebraically closed field k, the fibre of the module of differentials has the dimension of the Zariski cotangent space 𝔪/𝔪².

- `residue_algebraMap_surjective`: the structure map k → S/𝔪 is surjective, and `exists_algHom_section_residue` gives a k-algebra section σ of S → S/𝔪.
- `cotangentDerivationOfSection`: for any k-algebra section σ of S → S/I, the k-derivation of S into I/I² sending s to the class of s − σ(s mod I) (`cotangentDerivationOfSection_apply`; `sub_quotientSection_mem` puts s − σ(s mod I) in I).
- `kerCotangentToTensor_injective` and `kerCotangentToTensor_surjective`: the conormal map 𝔪/𝔪² → (S/𝔪) ⊗_S Ω(S/k) is injective and surjective.
- `finrank_kaehler_baseChange_eq_finrank_cotangent`: (S/𝔪) ⊗_S Ω(S/k) and 𝔪/𝔪² have the same dimension over S/𝔪.

Injectivity uses the derivation attached to the section σ, through which the conormal map is inverted on generators. Surjectivity holds because Ω((S/𝔪)/k) vanishes, the residue field being k. The dimension equality transports the resulting linear equivalence to scalars in S/𝔪.

The module docstring also announces definitions and results on an element whose differential generates a free summand of the differentials (Stacks 00TW); they are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00TR](https://stacks.math.columbia.edu/tag/00TR) | `finrank_kaehler_baseChange_eq_finrank_cotangent` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 II 4.10 | `kerCotangentToTensor_injective` | (i)⇒(iv), (iv) |
| SGA | 1 II 5.9 | `kerCotangentToTensor_injective` | (ii) |
| SGA | 3 III 4.25 | `kerCotangentToTensor_injective` | (ii), special case |
| EGA | 0 20.6.22 | `kerCotangentToTensor_surjective` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Smooth/CotangentAtMaximalIdeal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 8 are kept. The 8 left out are not needed by the results for which the extract is made: `HasDerivationOne`, `HasFreeSummandDifferential`, `hasFreeSummandDifferential_iff_hasDerivationOne`, `isUnit_natCast_succ_of_algebra_rat`, `mem_span_pow_of_derivation_eq_one`, `nonzerodivisor_of_hasFreeSummandDifferential`, `not_isNilpotent_of_hasFreeSummandDifferential`, `pow_mul_mem_span_pow_succ`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
