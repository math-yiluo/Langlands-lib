# Lifting regular sequences from the closed fibre

Module `StacksFrontier.RingTheory.Flat.RegularSequenceOverBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R → S be a local homomorphism of commutative local rings with `(algebraMap R S).EssentiallyOfFinitePresentation` (this library's predicate), 𝔪 the maximal ideal of R, and M a finitely presented S-module that is flat over R. The fibre M/𝔪M is `M ⧸ Ideal.map (algebraMap R S) 𝔪 • ⊤`.

- `Module.Flat.isSMulRegular_and_flat_quotient_smul_of_isSMulRegular_maximalIdeal` (Tag 046Z, module form): if multiplication by f ∈ S is injective on M/𝔪M, it is injective on M and M/fM is R-flat.
- `Module.Flat.isRegular_and_flat_quotient_ofList_smul_of_isRegular_maximalIdeal` (Tag 0470, module form): a list `fs` that is `RingTheory.Sequence.IsRegular` on M/𝔪M is regular on M, and `M ⧸ Ideal.ofList (fs.take i) • ⊤` is R-flat for every i.

For one element, the proof applies the closed-fibre criterion of Tag 046Y to multiplication by f and identifies its cokernel with M/fM. The list theorem inducts on the length, using the one-element case and the isomorphism that interchanges quotienting by f and reduction modulo 𝔪.

Mathlib's `IsRegular` includes the condition that the final quotient is nonzero. The ring case M = S, which the module docstring lists as a main result, is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [046Z](https://stacks.math.columbia.edu/tag/046Z) | `Module.Flat.isSMulRegular_and_flat_quotient_smul_of_isSMulRegular_maximalIdeal` | Stated in module form (the source's case is `M := S`), with `𝔪M` spelled `Ideal.map (algebraMap R S) (maximalIdeal R) • (⊤ : Submodule S M)` and `fM` spelled `Ideal.span {f} • ⊤`, and \"nonzerodivisor\" spelled `IsSMulRegular`. Hypothesis (1) is `RingHom.EssentiallyOfFinitePresentation` (Definition 00QM (2)), Mathlib having no such predicate. The two conclusions are conjoined; see the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 11.3.8 | `Module.Flat.isSMulRegular_and_flat_quotient_smul_of_isSMulRegular_maximalIdeal` | (c) ⇒ (a), special case |
| EGA | 0 15.1.16 | `Module.Flat.isRegular_and_flat_quotient_ofList_smul_of_isRegular_maximalIdeal` | c)=>a), ess fin pres |
| EGA | 0 15.1.17 | `Module.Flat.isRegular_and_flat_quotient_ofList_smul_of_isRegular_maximalIdeal` | (f_i) is M-regular |
| EGA | IV 11.3.8 | `Module.Flat.isRegular_and_flat_quotient_ofList_smul_of_isRegular_maximalIdeal` | c) ⇒ a) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/RegularSequenceOverBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `Module.Flat.isRegular_and_flat_quotient_ofList_of_isRegular_map_maximalIdeal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
