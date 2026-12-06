# Lifting a bounded-above acyclic complex across a quotient

Module `StacksFrontier.Homology.LiftAcyclicComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring, `I` an ideal and `P` a predicate on `R`-modules such that every module satisfying `P` is projective, `P (M₁ ⊞ M₂)` and `P M₁` imply `P M₂`, and a map between modules satisfying `P` is surjective as soon as `R/I ⊗_R f` is.

- `exists_lift_acyclic_complex` (Stacks 0BC9): under these hypotheses, every strictly bounded above, acyclic cochain complex `E` of `R/I`-modules whose terms are isomorphic to `R/I ⊗_R M` with `P M` lifts to a strictly bounded above, acyclic complex `PC` of `R`-modules with all terms satisfying `P`, together with an isomorphism of complexes `R/I ⊗_R PC ≅ E`.

The work is done over `R` with the reduction `M ↦ M/IM` (`redFunctor`, `reduceComplex`), the three hypotheses bundled as `LiftingHypotheses` and the form of the terms as `HasTermsForm`; `exists_lift_of_exactAt` is the statement in these terms, and the main theorem is deduced from it by restricting scalars along `R → R/I` and identifying `R/I ⊗_R M` with `M/IM`. First `E` is shown contractible (`nonempty_homotopy_id_zero_of_hasTermsForm`): a contracting homotopy is built by descending recursion from the bound, using projectivity of the modules `M` to lift maps along surjections between modules killed by `I`. Then the differentials and the contracting homotopy are lifted together, again by descending recursion, correcting each new component so that `δ ≫ δ = 0` and the homotopy identity hold (`exists_lift_of_homotopy_id_zero`). The lift is contractible, hence acyclic.

`P` is not assumed closed under isomorphism; the terms of the lift are the chosen modules `M`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BC9](https://stacks.math.columbia.edu/tag/0BC9) | `exists_lift_acyclic_complex` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/LiftAcyclicComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 56 declarations of the source file 54 are kept. The 2 left out are not needed by the results for which the extract is made: `LiftAcyclic.redFunctor_map`, `LiftAcyclic.redFunctor_obj`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
