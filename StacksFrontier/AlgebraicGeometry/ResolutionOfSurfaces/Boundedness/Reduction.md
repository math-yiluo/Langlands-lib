# Uniform cohomology length on normal modifications

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.Reduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X ⟶ Spec A` with `A` commutative, `AlgebraicGeometry.firstCohomologyAsBaseModule` is `H¹(X, 𝒪_X)`, the first right derived functor of global sections on sheaves of `𝒪_X`-modules applied to `𝒪_X`. It becomes an `A`-module by restriction of scalars along `A ⟶ Γ(X, 𝒪_X)`.

For a domain `A`, `IsReductionToRationalSingularitiesPossible A` means that a single `n ∈ ℕ` bounds the `A`-module length of this `H¹` for every normal scheme `X` with a modification `X ⟶ Spec A`. This is a uniform-boundedness predicate, not the vanishing of the cohomology groups.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B4N](https://stacks.math.columbia.edu/tag/0B4N) | `IsReductionToRationalSingularitiesPossible` | reduction_to_rational_singularities_possible |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/Reduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
