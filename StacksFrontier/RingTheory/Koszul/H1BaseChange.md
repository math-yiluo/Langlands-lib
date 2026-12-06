# First Koszul homology under base change

Module `StacksFrontier.RingTheory.Koszul.H1BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

When the quotient by a finite sequence is flat over the base ring, every class in first Koszul homology after base change comes from the scalar extension of first homology before base change.

Let B and A′ be commutative A-algebras, f a finite sequence in B and J its generated ideal. The sequence `KoszulH1.fp f` in B ⊗[A] A′ has entries fᵢ ⊗ 1. The definition `KoszulH1.H1` presents first homology as the kernel of the Koszul functional modulo the span of the trivial Koszul relations. The class map `KoszulH1.toH1` is the quotient map.

`KoszulH1.cmp` is the canonical A-linear map from `H1 f` tensored with A′ over A to `H1 (fp f)`. It sends [z] ⊗ a′ to the class of the vector with coordinates zᵢ ⊗ a′. If B/J is A-flat, `KoszulH1.cmp_surjective` proves that it is surjective for every A′.

The degree-one differential factors through its image J. Flatness of B/J keeps the inclusion of J into B injective after tensoring, while right exactness gives the kernel of the tensored differential as the image of the tensored cycles. Passing to classes gives the result; the file names Tag 00HL for the flatness input.

The conclusion is surjectivity. The flatness hypothesis `hflat` concerns B/J as an A-module. A docstring of the file gives A = B = ℤ, f = (p), and A′ = ℤ/p for a prime p as a failure of surjectivity when that quotient is nonflat.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [063Q](https://stacks.math.columbia.edu/tag/063Q) | `cmp_surjective` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 1.1.3 | `H1` | (f) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Koszul/H1BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 36 declarations of the source file 35 are kept. The 1 left out are not needed by the results for which the extract is made: `KoszulH1.mem_relInKer_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
