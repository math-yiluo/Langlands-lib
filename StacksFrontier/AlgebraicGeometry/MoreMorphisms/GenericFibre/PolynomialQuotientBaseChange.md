# Base change of a polynomial hypersurface quotient

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.PolynomialQuotientBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative `R`-algebra `K` and any index type, `MvPolynomial.tensorEquivOfBaseChange` identifies `R[xᵢ] ⊗[R] K` with `K[xᵢ]` as `R`-algebras; by `tensorEquivOfBaseChange_tmul` it sends `p ⊗ₜ x` to `x • p.map (algebraMap R K)`. It is built from Mathlib's `algebraTensorAlgEquiv` by swapping the factors. `MvPolynomial.quotientSpanTensorEquiv` identifies `(R[xᵢ] ⧸ (P)) ⊗[R] K` with `K[xᵢ] ⧸ (P^φ)`, where `P^φ` is the coefficientwise image of `P`, using the base change of a quotient.

Over a field `K`, `MvPolynomial.isDomain_quotient_span_singleton` proves that the quotient by an irreducible polynomial is a domain, since the polynomial ring is a unique factorisation domain and the polynomial is prime. `MvPolynomial.isDomain_quotientSpan_tensor` applies this: if `K` is a field and `P^φ` is irreducible, `(R[xᵢ] ⧸ (P)) ⊗[R] K` is a domain. No finiteness of the index type is assumed.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 III 4.6.6 | `isDomain_quotient_span_singleton` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/PolynomialQuotientBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `MvPolynomial.tensorEquivOfBaseChange_algebraMap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
