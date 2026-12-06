# The normalized exceptional dualizing complex

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.ExceptionalDualizingComplexNormalized`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a rational surface singularity situation, let `f : X ⟶ Spec A` be the blowup in the maximal ideal, `i : E ⟶ X` its exceptional curve, `j : Spec κ ⟶ Spec A` the residue point and `g : E ⟶ Spec κ` the induced map. `nonempty_twistedInverseImage_exceptional_iso_dualizingComplexOverField` gives an isomorphism from `i^! f^!` of the sheafification of `ω_A` placed in degree `−dim A` to `Stacks.Duality.dualizingComplexOverField g`, which is `g^!` of the structure sheaf in degree zero. The hypothesis is that `ω_A` placed in some degree `n` is a dualizing complex of `A`; `n` is not assumed known.

The proof evaluates `j^!` of `ω_A` in degree `−dim A` as the residue field in degree zero, and the comparison of twisted inverse images around the exceptional square, `i^! f^! ≅ g^! j^!`, then gives the result. `derivedTildeSingleUliftSelfIsoStructureSheaf` identifies the sheafification of `R` in degree zero with the structure sheaf of `Spec R` in degree zero. This is a complex-level comparison, not the isomorphism of the exceptional dualizing module with the dualizing sheaf of `E`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/ExceptionalDualizingComplexNormalized.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
