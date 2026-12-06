# Fibrewise flatness and essential finite presentation

Module `StacksFrontier.RingTheory.Flat.FibrewiseCriterionEssFPBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R → S → S′ be local homomorphisms of commutative local rings, with R → S essentially of finite type (`Algebra.EssFiniteType`) and R → S′ essentially of finite presentation (`RingHom.EssentiallyOfFinitePresentation`). Let M be a nonzero finitely presented S′-module, flat over R, with compatible scalar actions, and let 𝔪 be the maximal ideal of R. If M/𝔪M is flat over S/𝔪S, `Module.essentiallyOfFinitePresentation_and_flat_and_flat_of_flat_quotient_maximalIdeal` proves that R → S is essentially of finite presentation, S is flat over R, and M is flat over S. Here 𝔪S is `(maximalIdeal R).map (algebraMap R S)` and 𝔪M is `𝔪S • ⊤` over S.

Two auxiliary public declarations: `Stacks.Flatness.FibrewiseCriterionEssFP.quotAddEquivOfCoeEq` identifies the additive quotient groups M/P and M/Q for submodules P, Q over possibly different rings with the same underlying set, and `Stacks.Flatness.FibrewiseCriterionEssFP.coe_map_smul_top` shows that (𝔪A)M over a compatible R-algebra A and 𝔪M over R have the same elements, for any ideal 𝔪 of R.

The proof writes S as a quotient B/J of a localization B of a polynomial algebra in finitely many variables at a prime, so that B is essentially of finite presentation over R and B/𝔪B is Noetherian. It lifts finitely many generators of the image of J in B/𝔪B to a finitely generated J₀ ⊆ J. For each x ∈ J, the quotient B/(J₀ + (x)) has the same closed fibre as S, so the criterion for essentially finitely presented algebras makes it flat over R; the comparison of ideals with flat quotients, using that 𝔪B lies in the Jacobson radical, puts x in J₀. Thus J is finitely generated, R → S is essentially of finite presentation, and the same fibrewise criterion gives the two flatness conclusions. Only the auxiliary fibre B/𝔪B is required to be Noetherian, not R.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05UV](https://stacks.math.columbia.edu/tag/05UV) | `Module.essentiallyOfFinitePresentation_and_flat_and_flat_of_flat_quotient_maximalIdeal` | "Essentially of finite type" is Mathlib's `Algebra.EssFiniteType` (Definition 00QM (1)); "essentially of finite presentation" is `RingHom.EssentiallyOfFinitePresentation` (Definition 00QM (2)), Mathlib having no such predicate. The chain `R → S → S'` is `IsScalarTower R S S'`, `𝔪S` is `(maximalIdeal R).map (algebraMap R S)` and `𝔪M` is `𝔪S • ⊤` over `S`, so that the fibre `M/𝔪M` is a module over the ring `S/𝔪S`. "`M` is not zero" is `Nontrivial M`. The three conclusions are conjoined; see the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 1.4.1 | `isNoetherianRing_quotient_map_mvPolynomial` | more general |
| EGA | IV 11.3.10 | `Module.essentiallyOfFinitePresentation_and_flat_and_flat_of_flat_quotient_maximalIdeal` | special case |
| SGA | 1 I 5.9 | `Module.essentiallyOfFinitePresentation_and_flat_and_flat_of_flat_quotient_maximalIdeal` | partial |
| SGA | 1 IV 5.9 | `Module.essentiallyOfFinitePresentation_and_flat_and_flat_of_flat_quotient_maximalIdeal` | (ii) ⇒ (i) |
| SGA | 3 VIB 1.3.0 | `Module.essentiallyOfFinitePresentation_and_flat_and_flat_of_flat_quotient_maximalIdeal` | special case |
| SGA | 3 VIB 12.7 | `Module.essentiallyOfFinitePresentation_and_flat_and_flat_of_flat_quotient_maximalIdeal` | special case |
| SGA | 3 VIB 2.5 | `Module.essentiallyOfFinitePresentation_and_flat_and_flat_of_flat_quotient_maximalIdeal` | flatness clause |
| SGA | 3 X 3.5 | `Module.essentiallyOfFinitePresentation_and_flat_and_flat_of_flat_quotient_maximalIdeal` | Flat case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/FibrewiseCriterionEssFPBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 15 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Flatness.FibrewiseCriterionEssFP.le_sup_smul_of_flat_quotient`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 8 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
