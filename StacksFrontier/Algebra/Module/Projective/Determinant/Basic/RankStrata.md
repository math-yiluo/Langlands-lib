# Rank strata and the determinant submodule

Module `StacksFrontier.Algebra.Module.Projective.Determinant.Basic.RankStrata`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite projective module `M` over a commutative ring `R`, `rankLocus M n` is the subset of `Spec R` where the localized rank is `n`. By local constancy this subset is clopen (`rankLocus_isClopen`); `rankIdempotent` chooses its idempotent `eₙ`, with `D(eₙ) = rankLocus M n` by `rankIdempotent_spec`. Distinct idempotents are orthogonal (`rankIdempotent_mul_eq_zero_of_ne`). `component` is `eₙ • ⋀[R]^n M` inside the exterior algebra, and `ProjectiveDeterminant.submodule` is the sum of all components. `module` and `inclusion` give the associated module and its embedding into the exterior algebra.

Exterior powers of `M` are finite projective since `M` is a retract of a finite free module. Each component is an idempotent image of its exterior power, hence finite projective (`component_finite_projective`); `eₙ` acts as the identity on its component. Quasicompactness gives a finite set of rank strata covering the spectrum (`exists_finset_rankLocus_cover`). Strata and components outside it are empty and zero, respectively, so `submodule_eq_iSup_finset_cover` computes the determinant sum on that finite set. No constant-rank hypothesis on `M` is made.

The separate criterion `invertible_of_rankAtStalk_eq_one` asserts that a finite projective module `P` with rank one at every prime is invertible (`Module.Invertible`). Composing the contraction `Dual P ⊗ P → R` with the scalar action `R → End P` gives the canonical isomorphism `Dual P ⊗ P ≅ End P`, since `φ(x) • y = φ(y) • x` holds locally; the scalar action is injective because the localizations at maximal ideals are free of rank one, so the contraction is bijective.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 X 6.2 | `submodule` | special case |
| SGA | 6 V 2.2 | `exteriorPower_finite_projective` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/Projective/Determinant/Basic/RankStrata.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 25 are kept. The 1 left out are not needed by the results for which the extract is made: `ProjectiveDeterminant.rankIdempotent_eq_zero_of_not_mem_finset_cover`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
