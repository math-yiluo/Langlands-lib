# Two flat-module lemmas for relatively flat complexes

Module `StacksFrontier.Homology.RelativelyPerfect.FlatComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file holds two private lemmas on modules.

- `baseChange_injective_of_isPushout`: let B be the pushout of R → S and R → A, and let 0 → M → N → P → 0 be an exact sequence of A-modules (with compatible R-module structures) with P flat over R. Then the first map stays injective after base change to B. The proof identifies B ⊗_A M with S ⊗_R M (`Algebra.IsPushout.cancelBaseChange`) and uses that tensoring with S preserves the injectivity because P is R-flat.
- `flat_of_exact`: the kernel of a surjection between flat modules is flat, tested by preservation of injective maps under tensor product, using flatness of the middle and final modules.

The module docstring announces the characterization of relatively perfect objects by bounded complexes of relatively flat, finitely presented modules (Stacks 0DHV), which is not in the file; a section of variables for it remains, with no declaration.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 20.6.21 | `flat_of_exact` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/RelativelyPerfect/FlatComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 2 are kept. The 7 left out are not needed by the results for which the extract is made: `PseudoCoherence.exists_finite_free_surjective_finitePresentation_ker`, `PseudoCoherence.exists_small_finite_free_surjective_finitePresentation_ker`, `PseudoCoherence.isRelativelyPerfect_iff_exists_bounded_flat_finitePresentation`, `PseudoCoherence.pseudoCoherentFrom_single_of_flat_finitePresentation`, `PseudoCoherence.pseudoCoherentFrom_single_of_pos`, `PseudoCoherence.pseudoCoherent_single_of_finite_free`, `PseudoCoherence.pseudoCoherent_single_of_flat_finitePresentation`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
