# A monomorphism on first right derived functors from a pullback

Module `StacksFrontier.Homology.DerivedIndexing.PullbackFirstDerivedMono`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F` be additive and left exact between abelian categories, with enough injectives in the source. In a pullback square with top arrow a monomorphism `ι : M ⟶ M'` and bottom arrow a monomorphism `κ : N ⟶ N'`, `mono_rightDerived_one_map_of_isPullback` gives that `R¹F(ι)` is monic if `R¹F(N) = 0` and `F(κ)` is epic.

The long exact sequence for `κ` makes `F(N') ⟶ F(coker κ)` epic, but this map is zero because `F(κ)` is epic. The pullback induces a monomorphism `coker ι ⟶ coker κ`; left exactness therefore forces `F(coker ι) = 0`. The long exact sequence for `ι` then gives the claimed monomorphism. Here `F` is read as `R⁰F`, through `toRightDerivedZero`, and the long exact sequences are those of `rightDerivedDeltaFunctorOfEnoughInjectives F`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedIndexing/PullbackFirstDerivedMono.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
