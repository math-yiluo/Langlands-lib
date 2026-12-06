# Exact restriction of sheaves of modules to slices

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CokernelFinitePresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of rings on a site `(C,J)`. In `Stacks.SheafOfModules.LocalCokernel`, `overFunctor_preservesFiniteLimits` and `overMap_preservesFiniteLimits` concern restriction from the site to a slice and restriction between slices along an arrow `V → U`, respectively. Evaluation of a restricted module sheaf amounts to evaluation at the corresponding object of the source site, so preservation of finite limits is checked objectwise.

An epimorphism is locally surjective on the underlying presheaves of abelian groups (`locallySurjective_of_epi`) under the abelian-group sheafification and locally bijective weak-equivalence hypotheses. Local surjectivity is preserved by the functors of sites defining these restrictions, giving `overFunctor_preservesEpimorphisms` and `overMap_preservesEpimorphisms` under these hypotheses on the source. If both source and target have weak and full sheafification and locally bijective weak equivalences for abelian groups, then `overFunctor_preservesFiniteColimits` and `overMap_preservesFiniteColimits` follow from `finiteColimits_of_finiteLimits_epi`: an additive functor of abelian categories preserving finite limits and epimorphisms is right exact and preserves finite colimits.

Of the results listed in the module docstring, only these preservation statements are in this file: the finite-presentation theorem for cokernels (Tag 0H98) and its auxiliary lemmas on transported presentations and local lifts are not.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CokernelFinitePresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 10 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
