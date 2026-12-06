# Domain tensor products over an algebraically closed field

Module `StacksFrontier.RingTheory.GeometricallyIrreducible.SeparableClosure.AlgClosedBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over an algebraically closed field, the tensor product of two extension fields is a domain when one extension is finitely generated as a field. The file proves this by specializing rational function variables and applies it over a perfect base.

## Main results

- `algClosedBase_tensor_isDomain` gives the domain result for an algebraically closed field `Ω`, an arbitrary extension `Ebar`, and a finitely generated field extension `F'` of `Ω`.
- `algClosedBase_alg_closed_in_fracTensor` shows that if `K₀` is presented as a rational function field over `Ω` and `Ebar ⊗[Ω] K₀` is a domain, every element of its fraction field integral over `K₀` comes from `K₀`. In particular, `sepClosed_K0_in_M` gives trivial relative separable closure there.
- `tensorAlgClosed_perfectBase_isDomain` gives that `Ebar ⊗[P] L'` is a domain for a perfect field `P`, an algebraically closed extension `Ebar`, and a finitely generated extension `L'` with trivial relative separable closure over `P`.

For the relative closure result, clearing denominators gives a polynomial relation for a quotient of tensors. Specializing the variables in `Ω` where the leading coefficient and the denominator survive forces the specialized quotient into `Ω`. Comparing basis coordinates over the infinite field shows that the original quotient lies in `K₀`. For the domain result, a separating transcendence basis reduces to this rational-function case and then to a finite separable tensor product that is a field. The perfect-base case first extends scalars to the algebraic closure of `P` inside `Ebar`.

The relative closure result takes `hAlg` to specify the right-factor algebra map `k ↦ 1 ⊗ k`. The intermediate `tensorAlgClosed_algClosedBase_isDomain` assumes `hF`, asserting that `Ω ⊗[P] L'` is a field. In the perfect-base result, `perfectBase_algClosure_tensor_isField` supplies `hF` from trivial relative separable closure.

## References

The comments relate the rational-function step to Stacks Project Tag 037K and Tag 04KZ.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 XXIV 3.9.1 | `algClosedBase_mvpoly_eq_zero_of_vanish` | infinite residue fields |
| EGA | IV 4.3.2 | `algClosedBase_tensor_isDomain` | special case |
| EGA | IV 4.3.6 | `algClosedBase_tensor_isDomain` | special case |
| EGA | IV 4.3.9 | `algClosedBase_tensor_isDomain` | special case |
| EGA | IV 4.3.6 | `tensorAlgClosed_perfectBase_isDomain` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyIrreducible/SeparableClosure/AlgClosedBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 24 are kept. The 1 left out are not needed by the results for which the extract is made: `algClosedBase_mvpoly_exists_eval_ne_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
