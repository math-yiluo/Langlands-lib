# Cohen–Macaulayness under polynomial base change

Module `StacksFrontier.RingTheory.CohenMacaulay.MvPolynomial`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a Noetherian ring, polynomial base change in finitely many variables preserves Cohen–Macaulayness of a finite module. The theorem `Module.IsCohenMacaulay.mvPolynomial_of_isBaseChange` accepts an abstract base-change module and map, not only a specified tensor-product model.

The proof reduces to one variable. At a prime of the polynomial algebra, a maximal regular sequence from the localization at its contracted prime stays regular by flatness. If the fibre prime requires another step, a polynomial with a coefficient outside the contracted prime and its higher coefficients inside supplies one more regular element on the quotient. The last quotient has support dimension zero locally, giving the depth equality. The ring case `Module.IsMaximalCohenMacaulay.of_isLocalization_atPrime_mvPolynomial` takes M = R: if R is Noetherian and every localization of R at a prime is a Cohen–Macaulay local ring, then so is every localization of `MvPolynomial σ R` at a prime, for finite σ.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AAI](https://stacks.math.columbia.edu/tag/0AAI) | `IsCohenMacaulay.mvPolynomial_of_isBaseChange` | The base change `M ⊗_R R[x_1, …, x_n]` is presented abstractly, as an `S`-module `N` with an `R`-linear `f : M →ₗ[R] N` satisfying `IsBaseChange S f` for `S = MvPolynomial σ R`, as in tag 0AAG and in Mathlib's `RingTheory.Sequence.IsWeaklyRegular.of_flat_of_isBaseChange`; the variables are indexed by an arbitrary finite type rather than by `Fin n`; and the finiteness of `M`, which the source keeps inside Definition 0AAH, is assumed explicitly. See the module docstring. |
| [00ND](https://stacks.math.columbia.edu/tag/00ND) | `Module.IsMaximalCohenMacaulay.of_isLocalization_atPrime_mvPolynomial` | Cohen-Macaulayness of a Noetherian local ring is `Module.IsMaximalCohenMacaulay S S` (Definition 00N8); that of a Noetherian ring (Definition 00NC) is spelled out as a condition on its localizations at primes, the hypothesis at the concrete `Localization.AtPrime` and the conclusion at an abstract `IsLocalization.AtPrime`; `R[x_1, …, x_n]` is `MvPolynomial σ R` for finite `σ`. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 5.5.3 | `eq_of_le_of_comap_C_eq` | partial |
| EGA | 0 16.5.7 | `depth_eq_supportDim_of_isRegular_of_supportDim_quot_eq_zero` | more general |
| EGA | IV 6.11.9 | `isCohenMacaulay_polynomialModule` | partial |
| EGA | IV 6.3.6 | `isCohenMacaulay_polynomialModule` | special case |
| EGA | IV 7.5.3 | `isCohenMacaulay_polynomialModule` | (iii), special case |
| EGA | IV 6.11.9 | `isCohenMacaulay_of_isBaseChange_polynomial` | special case |
| EGA | IV 6.3.6 | `isCohenMacaulay_of_isBaseChange_polynomial` | special case |
| EGA | IV 6.11.9 | `isCohenMacaulay_tensor_of_polynomial_algEquiv` | special case |
| EGA | IV 6.3.6 | `IsCohenMacaulay.mvPolynomial_of_isBaseChange` |  |
| EGA | IV 6.11.9 | `IsCohenMacaulay.mvPolynomial_of_isBaseChange` | more general |
| EGA | IV 6.3.6 | `Module.IsMaximalCohenMacaulay.of_isLocalization_atPrime_mvPolynomial` |  |
| EGA | IV 6.11.9 | `Module.IsMaximalCohenMacaulay.of_isLocalization_atPrime_mvPolynomial` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/CohenMacaulay/MvPolynomial.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 64 declarations of the source file 60 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.CohenMacaulay.PolynomialAlgebra.image_map_setOf_isRegular`, `Stacks.CohenMacaulay.PolynomialBaseChange.coeff_C_smul`, `Stacks.CohenMacaulay.PolynomialBaseChange.exists_forall₂`, `Stacks.CohenMacaulay.PolynomialBaseChange.map_C_comap_C_ne_of_isMaximal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 12 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
