# Eventual descent of closed immersions

Module `StacksFrontier.AlgebraicGeometry.Limits.RelativeApproximation.ClosedImmersionDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Suppose a directed inverse system of quasi-compact quasi-separated schemes over a quasi-compact quasi-separated base `S` has closed-immersion transitions and locally finite-type structural maps. Suppose its limit map to `S`, induced by the compatible structural maps, is a closed immersion. If the index preorder is small relative to the scheme universe, `eventually_isClosedImmersion` proves that all sufficiently late structural maps are closed immersions.

Over an affine base open one works on a sufficiently late affine restriction and uses the colimit of rings. The limit surjection lets finitely many algebra generators of a finite-type stage algebra acquire base-ring representatives at a later stage. `RingHom.surjective_of_map_generators` gives the underlying algebra implication: if a surjection from a generated `R`-algebra `B` to `C`, agreeing on `R` with a map `R → C`, sends the generators of `B` into the image of `R → C`, then `R → C` is surjective, by polynomial evaluation. A finite affine cover gives a common bound on the stages; closed immersions persist under the closed-immersion transitions. Transport through a small order model gives the stated index generality. The corresponding descent of immersions, over a base that is only quasi-separated, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/RelativeApproximation/ClosedImmersionDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 21 are kept. The 10 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.LimitTail`, `AlgebraicGeometry.eventually_isImmersion`, `AlgebraicGeometry.eventually_isImmersion_of_indexSmall`, `AlgebraicGeometry.eventually_isImmersion_of_preimage_eq_top`, `AlgebraicGeometry.exists_isClosedImmersion_lift_of_isImmersion`, `AlgebraicGeometry.exists_isClosedImmersion_lift_preimage_eq_top`, `AlgebraicGeometry.liftToOpen`, `AlgebraicGeometry.liftToOpen_comp`, `AlgebraicGeometry.liftToOpen_naturality`, `AlgebraicGeometry.limitTailOverEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
