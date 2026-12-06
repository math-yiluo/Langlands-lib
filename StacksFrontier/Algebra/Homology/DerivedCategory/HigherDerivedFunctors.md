# The unbounded right derived functor of an exact functor

Module `StacksFrontier.Algebra.Homology.DerivedCategory.HigherDerivedFunctors`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F : A ⥤ B be an exact additive functor between abelian categories with chosen derived categories. `functorKtoD` applies F on homotopy categories and then localizes, and `RF` is the induced functor `mapDerivedCategory` on derived categories. `mapHomotopyCategory_inverts_quasiIso` shows that `functorKtoD` inverts quasi-isomorphisms: by the factorization isomorphism `mapDerivedCategoryFactorsh` it is localization followed by RF. The comparison `canonical` is the inverse of that isomorphism, hence invertible.

`everywhere_defined` proves that `functorKtoD` has a pointwise right derived functor along quasi-isomorphisms and that RF with `canonical` is a right derived functor of it; both follow from the inverting lemma, the second because `canonical` is an isomorphism. This is the unbounded existence clause of Tag 015F; the other clauses discussed in the file's opening comment are not stated here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [015F](https://stacks.math.columbia.edu/tag/015F) | `everywhere_defined` | (3) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/HigherDerivedFunctors.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 7 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
