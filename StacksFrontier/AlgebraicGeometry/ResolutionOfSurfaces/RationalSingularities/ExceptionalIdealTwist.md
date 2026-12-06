# Exceptional ideal powers as twists on a blowup

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.ExceptionalIdealTwist`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be the blowup of `Spec A` in the maximal ideal of a local ring `A`, `ℐ` the ideal sheaf of the exceptional divisor and `𝒪_X(n)` the twists. `exceptionalIdealModuleIsoTwistSheaf` identifies `ℐ` with `𝒪_X(1)`. `twistSheafAddIso` gives `𝒪_X(a) ⊗ 𝒪_X(b) ≅ 𝒪_X(a + b)`, `twistSheafZeroIso` gives `𝒪_X(0) ≅ 𝒪_X`, and `twistSheafCongr` reindexes along an equality of degrees. `exceptionalIdealPowIsoTwistSheaf` gives `ℐⁿ ≅ 𝒪_X(n)` for every `n ≥ 0` (part (3) of [Stacks, Tag 02OS] in every nonnegative degree). The induction starts with the zeroth ideal power, the structure sheaf, and in the step uses that `ℐⁿ ⊗ ℐ ≅ ℐⁿ⁺¹` by multiplication, since the exceptional ideal is an effective Cartier ideal. The powers on the left are powers as an ideal sheaf, not tensor powers of a module.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/ExceptionalIdealTwist.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
