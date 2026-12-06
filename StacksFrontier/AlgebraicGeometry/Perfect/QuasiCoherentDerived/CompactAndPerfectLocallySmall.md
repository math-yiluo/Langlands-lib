# Compact and perfect complexes on an affine scheme

Module `StacksFrontier.AlgebraicGeometry.Perfect.QuasiCoherentDerived.CompactAndPerfectLocallySmall`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R : CommRingCat.{u}`, with arbitrary chosen models of the derived categories `D(R)` and `D(𝒪_{Spec R})`. For an object `K` of the derived category with quasi-coherent cohomology on `Spec R` (`Stacks.Duality.quasiCoherentDerivedCategory (Spec R)`), `AlgebraicGeometry.isCompactObject_iff_isPerfect_spec_of_model` states that `K` is compact there (`StacksIsCompactObject.{u}`, tested on coproducts indexed in `Type u`) if and only if `K` is perfect in `D(𝒪_{Spec R})`. This is the affine case of Stacks Tag 09M1; nothing is said about other schemes.

The instance `AlgebraicGeometry.derivedTilde_additive` makes derived sheafification `derivedTilde R`, with values in the quasi-coherent derived category, additive. The proof writes `K` as the derived sheafification `M̃` of an object `M` of `D(R)`, since `derivedTilde R` is an equivalence (Stacks Tag 06Z0); compactness at a fixed index universe crosses an additive equivalence, compactness of `M` is perfectness of `M` (Stacks Tag 07LT), and perfectness of `M` is perfectness of `M̃` (Stacks Tag 08EB, `isPerfect_tilde_iff_of_model`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09M1](https://stacks.math.columbia.edu/tag/09M1) | `isCompactObject_iff_isPerfect_spec_of_model` | the affine case, both directions, at an arbitrary chosen derived category -- in particular at the locally small AlgebraicGeometry.Scheme.Modules.hasDerivedCategory, at which the companion AlgebraicGeometry.isCompactObject_iff_isPerfect_spec says nothing. The global case is not covered here |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/QuasiCoherentDerived/CompactAndPerfectLocallySmall.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
