# Weak generators and vanishing on the envelope of one object

Module `StacksFrontier.CategoryTheory.Triangulated.Generators`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a category with zero morphisms and a shift by `ℤ`, a property of objects `P` is a weak generator (`IsWeakTriangulatedGenerator`) if every object right orthogonal to all shifts of objects of `P` is zero. By `isWeakTriangulatedGenerator_iff` this holds if and only if every nonzero `K` admits an object `E` with `P E`, an integer `n` and a nonzero map `E ⟶ K⟦n⟧`; the proof uses only that shift functors are faithful and preserve zero morphisms.

For a single object `E` of a pretriangulated category with finite biproducts, `shiftCat E` is the class of objects isomorphic to some `E⟦n⟧`, `gen₁ E = smd (add (shiftCat E))` closes it under finite sums and then summands, `genN E (n + 1) = smd (starOp (gen₁ E) (genN E n))` adds extensions, and `gen E` is the union of the `genN E n`. By `hom_vanishing_iff_gen`, every map `E ⟶ K⟦i⟧`, `i ∈ ℤ`, vanishes if and only if every map `E' ⟶ K` from `E' ∈ gen E` vanishes. Forward, vanishing passes to `shiftCat E` through the shift adjunction, then through sums, summands and extensions (`vanish_shiftCat`, `vanish_add`, `vanish_smd`, `vanish_star`, by exactness of `Hom(-, K)` on a distinguished triangle) and by induction to every `genN E n` (`vanish_genN`). Backward, each shift of `E` lies in `gen E` (`shift_mem_gen`).

The module docstring also announces descriptions of the triangulated envelope of `P` and comparisons of classical, strong and weak generators; they are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09SJ](https://stacks.math.columbia.edu/tag/09SJ) | `IsWeakTriangulatedGenerator` | (3) |
| [09SJ](https://stacks.math.columbia.edu/tag/09SJ) | `isWeakTriangulatedGenerator_iff` | (3), in the source's literal form: for every nonzero K an integer n and a nonzero map E ⟶ K⟦n⟧ |
| [09SK](https://stacks.math.columbia.edu/tag/09SK) | `hom_vanishing_iff_gen` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/Generators.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 43 declarations of the source file 19 are kept. The 24 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
