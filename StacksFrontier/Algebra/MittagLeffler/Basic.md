# Mittag-Leffler criteria for finitely generated and projective modules

Module `StacksFrontier.Algebra.MittagLeffler.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R : Type u` be a commutative ring with `Small.{v} R` and `M : Type v` an `R`-module. The Mittag-Leffler condition is written out inline, in the form of condition (1) of Tag 059E: each map `f : P → M` from a finitely presented module admits `g : P → Q` with `Q` finitely presented and `Ker(f ⊗ id_N) = Ker(g ⊗ id_N)` for every module `N`, with `P`, `Q` and `N` ranging over `Type v`.

`Module.mittagLeffler_iff_finitePresentation_and_mittagLeffler_of_projective` (also stated as `Stacks.MittagLeffler.OfProjective.solution`) proves two implications under separate hypotheses: for finitely generated `M` the condition is equivalent to finite presentation, and for projective `M` the condition holds. For finite generation the comparison map `M ⊗ ∏ Q_α → ∏ (M ⊗ Q_α)` is surjective; the Mittag-Leffler condition is its injectivity and finite presentation its bijectivity, by results imported from other files. For projectivity, `M` is a retract of a direct sum of copies of `Shrink.{v} R`, which satisfies the condition by Tag 059P, and a split inclusion preserves the kernels after tensoring. `Module.mittagLeffler_of_projective` is the projective conclusion alone, also applying to free modules.

The module docstrings also announce the finitely generated case as a separate theorem and a part showing that `ℚ` is not Mittag-Leffler over `ℤ`; neither is in the file, and the retract lemma they name as a main result is private.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [059R](https://stacks.math.columbia.edu/tag/059R) | `Module.mittagLeffler_iff_finitePresentation_and_mittagLeffler_of_projective` | Items (1) and (3) together, over one module and with the two hypotheses as antecedents; the forms to cite are the two halves. Mittag-Leffler is spelled out inline as condition (1) of 059E, as in 059M, 059N and 059P. Test data in the universe of `M`, whence `Small.{v} R`. See the module docstring. |
| [059R](https://stacks.math.columbia.edu/tag/059R) | `Module.mittagLeffler_of_projective` | Items (2) and (3), with the projectivity an instance hypothesis; item (2), a free module, is this statement via `Module.Projective.of_free`. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/MittagLeffler/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 11 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
