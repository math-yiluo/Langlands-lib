# Quasi-isomorphisms of double-complex totalizations

Module `StacksFrontier.Algebra.Homology.TotalComplexQuasiIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For double complexes `Z`, `Z'` in an abelian category, indexed by `ℤ × ℤ` with cochain conventions in both directions and vanishing in second degrees `q < 0` and in columns `p < a` for one common integer `a`, `hasTotal_of_bounded` provides total complexes. If `f : Z ⟶ Z'` is a quasi-isomorphism on every column, `quasiIso_total_map` (Tag 0133 for a morphism, Weibel's acyclic assembly lemma) proves the same for `Tot(f)`. The proof projects onto the bottom column (`bottomProj`), whose total complex is its shift by `-a` (`totalSingleColumnUnit`), and compares the short exact sequences of total complexes obtained by deleting the bottom column; these are degreewise split (`totalBottomSES_shortExact`). Induction on `n - a`, with the four lemma on the long exact cohomology sequences, proves monomorphy and then epimorphy on `Hⁿ` (`mono_homologyMap_total_map`, `epi_homologyMap_total_map`). Two out of three for quasi-isomorphisms in the middle of a short exact sequence of complexes is `quasiIso_τ₂`. These declarations lie in the namespace `StacksDraft.TotalComplexQuasiIso`.

In the root namespace, for an augmentation `α : K ⟶ rowZero DA`, the structure `Hypotheses K DA α` requires `DiagonalFinite DA` (finitely many nonzero objects on each antidiagonal), vanishing in negative second degrees, exactness of each column in degrees `q ≠ 0`, and that each `αᵖ` identify `Kᵖ` with the kernel of `(DA.X p).d 0 1`. `hasTotal_of_diagonalFinite` gives the total complex. Given a total complex, `exists_comparisonMap_p` gives a quasi-isomorphism `K ⟶ Tot(DA)` whose component in degree `n` is `αⁿ` followed by the inclusion of the summand `(n, 0)`; `comparisonMapP` is this map as a definition, and `quasiIso_comparisonMapP` its quasi-isomorphism instance. The proof places `K` in row zero (`singleRowZero`, whose total complex is `K` by `isIso_totalSingleRowZeroUnit`), checks that the augmentation is a quasi-isomorphism on each column, and applies the bounded theorem to stupid truncations below the supports of three adjacent antidiagonals. This result needs no common lower bound on the columns.

The module docstring also announces the flipped resolution form of Tag 0133, the naturality of the comparison, its effect on cohomology, preservation of finite coproducts by additive functors, and Tag 0FKH on homotopy equivalences; none of these is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 11.3.1 | `DiagonalFinite` |  |
| EGA | 0 11.3.1 | `hasTotal_of_diagonalFinite` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/TotalComplexQuasiIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 126 declarations of the source file 94 are kept. The 32 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
