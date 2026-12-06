# Krull dimension of a finite-variable polynomial ring

Module `StacksFrontier.RingTheory.MvPolynomial.HypersurfaceDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field `k` and a finite type `ι`, `Stacks.MvPolynomial.ringKrullDim_mvPolynomial` proves that the Krull dimension of `MvPolynomial ι k` is `Nat.card ι`, as an element of `WithBot ℕ∞`. The proof applies Mathlib's formula `dim R[ι] = dim R + #ι` for a Noetherian ring `R` to the field `k`, whose Krull dimension is zero.

The module docstring announces results on heights of maximal ideals and on the dimension of a hypersurface `k[ι]/(f)`; these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 5.5.4 | `ringKrullDim_mvPolynomial` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/MvPolynomial/HypersurfaceDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.MvPolynomial.eq_natCast_of_add_one_eq`, `Stacks.MvPolynomial.height_eq_natCard_of_isMaximal`, `Stacks.MvPolynomial.ringKrullDim_quotient_span_singleton`, `Stacks.MvPolynomial.ringKrullDim_quotient_span_singleton_add_one`, `Stacks.MvPolynomial.ringKrullDim_quotient_span_singleton_one`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
