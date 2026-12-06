# Tensoring with the separable closure

Module `StacksFrontier.RingTheory.GeometricallyIrreducible.SeparableClosure.SeparableTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Throughout, `F` is a field and `K/F` a field extension with `separableClosure F K = ⊥`, that is, `F` is relatively separably closed in `K`.

## Main results

- `tensorSep_minpoly_irreducible`: if `α` in a field extension of `F` is integral over `F` with separable minimal polynomial, then the image of `minpoly F α` in `K[X]` is irreducible.
- `tensorSep_finite_isField`: for every finite intermediate field `L` of `SeparableClosure F`, `K ⊗[F] L` is a field.
- `geomIrred_tensor_sep_isDomain`: `K ⊗[F] SeparableClosure F` is a domain.

For the first result, a monic factor of the image of `minpoly F α` over `K` has coefficients separable over `F`, since its roots in an algebraic closure of `K` are roots of a separable polynomial over `F`; these coefficients therefore lie in `F`. For the second, a primitive element of `L` writes `K ⊗[F] L` as the quotient of `K[X]` by an irreducible polynomial. The third follows because `K ⊗[F] SeparableClosure F` is the directed union of the images of the fields `K ⊗[F] L`, whose maps into it are injective by flatness.

## Auxiliary results

`directedUnion_subdomain_isDomain` shows that a nontrivial commutative ring covered by a directed family of subrings (as `Subalgebra ℕ R`), each a domain, has no zero divisors. `finite_separableClosure_kernel_aux_domain` shows that `k' ⊗[k] FractionRing (MvPolynomial ι k)` is a domain for any field extension `k'/k`, as a localization of `MvPolynomial ι k'`.

## Watch for

The module docstring also announces the finiteness of the relative separable closure for a finitely generated field extension (Stacks Project Tag 037Q (2)) and base change along arbitrary separable algebraic extensions; neither is in this file.

## References

The comments relate `geomIrred_tensor_sep_isDomain` to Stacks Project Tag 0G33 and `finite_separableClosure_kernel_aux_domain` to Tag 037J.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 5.13.3 | `directedUnion_subdomain_isDomain` | (i), special case |
| EGA | IV 4.3.2 | `tensorSep_finite_isField` | special case |
| EGA | IV 4.3.6 | `tensorSep_finite_isField` | special case |
| EGA | IV 4.3.7 | `tensorSep_finite_isField` | special case |
| EGA | IV 6.7.4.1 | `tensorSep_finite_isField` | special case |
| EGA | IV 4.3.2 | `geomIrred_tensor_sep_isDomain` | special case |
| EGA | IV 6.7.4.1 | `geomIrred_tensor_sep_isDomain` | special case |
| SGA | 1 XIII 2.0.2 | `geomIrred_tensor_sep_isDomain` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyIrreducible/SeparableClosure/SeparableTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 7 are kept. The 4 left out are not needed by the results for which the extract is made: `essFiniteType_separableClosure`, `finite_separableClosure_kernel`, `part2`, `tensorSep_algSep_isDomain`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 8 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
