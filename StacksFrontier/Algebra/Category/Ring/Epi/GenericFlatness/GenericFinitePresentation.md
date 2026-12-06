# Generic freeness and generic finite presentation

Module `StacksFrontier.Algebra.Category.Ring.Epi.GenericFlatness.GenericFinitePresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file proves that over a domain R, a finite module M over a finite type R-algebra S becomes, after inverting one nonzero element f of R, finitely presented and free: S_f is a finitely presented R_f-algebra free as an R_f-module, and M_f is a finitely presented S_f-module free over R_f. It is one of four parts of the development of generic flatness; the overview is in `StacksFrontier.Algebra.Category.Ring.Epi.GenericFlatness.Noetherian`.

## Main result

`Algebra.exists_ne_zero_isFinitePresentationFreeAway` (Tag 051T): for R a domain, S of finite type over R and M a finite S-module, there is f ≠ 0 in R with `Algebra.IsFinitePresentationFreeAway R S M f`, the condition of Equation 051U.

## Proof

Write S as a quotient of a polynomial ring P. Since the localization of R at its nonzero divisors is a field, hence Noetherian, the kernel of P → S contains a finitely generated ideal J such that each element of the kernel is moved into J by some nonzero element of R (`exists_fg_le_ker_torsion`); so A = P/J is finitely presented over R and maps onto S with R-torsion kernel. In the same way M receives a surjection from a finitely presented A-module M' with R-torsion kernel. Generic freeness for finitely presented modules (Tag 051S, `Module.FinitePresentation.exists_ne_zero_free_localizedModule_away`) gives nonzero f₁ for A and f₂ for M', and f = f₁f₂ serves for both. A free localization over a domain has no R-torsion, so the torsion kernels die after inverting f, and the localizations of S and M are those of A and M', from which finite presentation and freeness are read off.

The private helpers cover passing freeness to further localizations and to multiples of f, killing torsion in a free localization, and finite presentation of a localization of a finitely presented algebra.

## Watch for

- The conclusion is the library's own predicate `Algebra.IsFinitePresentationFreeAway`, defined in `StacksFrontier.RingTheory.FinitePresentation.FreeAway`; it fixes particular models of R_f, S_f and M_f, and `Algebra.isFinitePresentationFreeAway_iff` transfers the conclusion to other models.

## References

Tags 051T, 051U, 051S and the section Tag 051Q.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [051T](https://stacks.math.columbia.edu/tag/051T) | `exists_ne_zero_isFinitePresentationFreeAway` | The four conclusions are the condition of Equation 051U, so they are cited as `Algebra.IsFinitePresentationFreeAway` rather than written out; that definition fixes the models of `R_f`, `S_f` and `M_f`, and `Algebra.isFinitePresentationFreeAway_iff` moves the conclusion to any other models. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 6.9.2 | `exists_ne_zero_isFinitePresentationFreeAway` | more general |
| SGA | 1 IV 6.7 | `exists_ne_zero_isFinitePresentationFreeAway` | more general |
| EGA | IV 8.9.4.1 | `exists_ne_zero_isFinitePresentationFreeAway` |  |
| EGA | IV 11.4.6 | `exists_ne_zero_isFinitePresentationFreeAway` | special case |
| EGA | IV 6.11.9 | `exists_ne_zero_isFinitePresentationFreeAway` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/Ring/Epi/GenericFlatness/GenericFinitePresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
