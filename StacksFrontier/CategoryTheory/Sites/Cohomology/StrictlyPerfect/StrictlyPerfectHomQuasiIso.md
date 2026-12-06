# Quasi-isomorphism invariance of Hom from a strictly perfect complex

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.StrictlyPerfectHomQuasiIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site `X` with all universes equal, `unitPower X r` is O^{⊕r} as an iterated binary biproduct (zero for r = 0, and `unitPower X r ⊞ O` at r + 1), and `IsFiniteFreeSummand X M` says that M is a retract of some `unitPower X r`. The theorem `homMap_quasiIso_of_isFiniteFreeSummand` shows that internal Hom out of a complex E with finitely many nonzero terms, each satisfying `IsFiniteFreeSummand`, carries a quasi-isomorphism f : F ⟶ G of targets to a quasi-isomorphism `homMap X (𝟙 E) f`. `homMap_quasiIso_of_bounded` is the same for E vanishing outside the degrees [a, a + r), and `homMap_single_quasiIso_of_unitPower`, `homMap_single_quasiIso_of_isFiniteFreeSummand` are the cases of a single term in one degree.

The proof starts with a unit in one degree (`homMap_quasiIso_of_unit`), passes to finite sums and then to retracts (`homMap_quasiIso_of_retract`). A degreewise split short exact sequence of sources induces a degreewise split sequence of Hom complexes with arrows reversed; the induced maps on these sequences give a two-out-of-three argument (`homMap_quasiIso_of_degreewiseSplit`). Applying this to the bottom-degree projection `bottomProjection` and its kernel proves the bounded case by induction on the length of the degree interval. The zero complex starts the induction (`homMap_quasiIso_of_isZero`).

The module docstring says that `IsStrictlyPerfect` is fixed at universe 0 and calls the degree split off by `bottomProjection` the top of the window; the predicate as defined in this library takes its universes as parameters, and the degree split off is the lowest one.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/StrictlyPerfectHomQuasiIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
