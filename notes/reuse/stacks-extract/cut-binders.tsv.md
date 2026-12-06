# `cut-binders.tsv`

This page holds the table `cut-binders.tsv` as it is, in the code block below. To use it, save the content of the block under that name.

```text
# Binder groups of `variable` commands that cannot be elaborated in the extract, found by compiling:
# module<TAB>binder group<TAB>why. tools/stx-extract.py removes them; tools/stx-autofix.py adds rows.
StacksFrontier.RingTheory.HomogeneousLocalization.DegreeZero.Construction	[SetLike.GradedSMul 𝒜 ℳ]	error at the binder: failed to synthesize instance of type class
StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedModuleAbelian	(f : M ⟶ N)	error at the binder: failed to synthesize instance of type class
```
