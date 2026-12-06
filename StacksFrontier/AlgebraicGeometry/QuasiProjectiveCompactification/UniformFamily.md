# Generating families in a common tensor degree

Module `StacksFrontier.AlgebraicGeometry.QuasiProjectiveCompactification.UniformFamily`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X ⟶ S` locally of finite type and an ample invertible module `L` on `X`, `eventually_familyImmersionTwist` proves `FamilyImmersionTwist f L d` for all sufficiently large natural degrees `d`. This gives a finite stalk-generating family of sections of `L⊗ᵈ` whose associated morphism into projective space over `S` is an immersion. Start with a family in one degree and multiply by a stalk-generating family in the complementary degree.

If `f` is locally of finite type, `L` relatively ample for `f`, and `S` quasi-compact, `exists_finite_affine_cover_familyImmersionTwist` obtains such families on the inverse images of a finite affine cover, for the restricted morphisms. A single positive degree works: take at least the maximum of the finitely many local thresholds. The families and dimensions of projective spaces need not agree between opens.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiProjectiveCompactification/UniformFamily.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
