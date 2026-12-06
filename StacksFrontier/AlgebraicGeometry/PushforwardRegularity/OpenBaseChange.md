# Restriction and pushforward along a scheme isomorphism

Module `StacksFrontier.AlgebraicGeometry.PushforwardRegularity.OpenBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an isomorphism of schemes `e : Y ≅ Z`, `pushforwardEquivalence` is the equivalence of module categories with functor `e_*` and inverse `(e⁻¹)_*`. The two natural comparisons with identity arise by identifying composites of pushforwards with pushforwards along the composite morphisms. `restrictFunctorIsoPushforwardInv` identifies restriction along `e` with direct image along `e⁻¹`, by uniqueness of the left adjoint to `e_*`. Both statements require an isomorphism, not just an open immersion. The module docstring announces base change along an open immersion of the target, for an arbitrary square and for the pullback square, a stalk comparison of Tag 0EY0 and two stability results for quasi-compact and quasi-separated morphisms; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PushforwardRegularity/OpenBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 2 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
