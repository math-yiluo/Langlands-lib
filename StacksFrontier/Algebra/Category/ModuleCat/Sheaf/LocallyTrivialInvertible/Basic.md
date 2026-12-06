# Sheaves of modules trivial on a covering are invertible

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyTrivialInvertible.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `𝒪` be a sheaf of commutative rings on a site `(C, J)` and `L` a sheaf of `𝒪`-modules. The file proves that if the restriction of `L` to `X i` is isomorphic to that of `𝒪` for every member of a family `X` satisfying `J.CoversTop X`, then `L` is invertible; in particular a sheaf of modules that is finite locally free of rank one is invertible, also on a ringed space.

## Main definitions and results

- `Stacks.SheafOfModules.DualBasisOne.ofIsoUnit`: a trivialization `φ : L|_U ≅ 𝒪|_U` gives a rank-one dual basis of `L` over `U`: the basis section is `φ⁻¹(1)` and the dual coordinate is `φ` read as a section of the dual. Helpers in the namespace `IsoUnit` check its two axioms; `termRestrict` and `unitOneOver` name the restriction from the terminal object of the slice and the section `1`.
- `Stacks.SheafOfModules.isInvertible_of_coversTop_iso_unit`: `L` is invertible if it has trivializations over the members of a family `X` with `J.CoversTop X`; `isInvertible_of_coversTop_nonempty_iso_unit` asks only for their existence.
- `isInvertible_of_isFiniteLocallyFreeOfRank_one`: an instance of the library's own class `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank L 1` (not Mathlib's) makes `L` invertible.
- `Stacks.RingedSpace.isInvertible_of_isFiniteLocallyFreeOfRank_one`: the same for a sheaf of modules on a ringed space `X`.

## Proof

Each trivialization gives a rank-one dual basis, and the imported criterion `isInvertible_of_dualBasisOne` concludes; the rank-one case first produces the trivializations on a covering.

## Points to watch

- `IsInvertible` is the library's own predicate, imported from elsewhere.
- Only one direction is proved here: locally free of rank one implies invertible.
- For a site `C : Type u` with `Category.{v} C`, both the rings and the modules live in universe `max u v`, as the dual sheaf requires. The ringed-space version is for `RingedSpace.{u, u}` and modules in universe `u`.
- The invertibility theorems on a site carry `J.WEqualsLocallyBijective AddCommGrpCat` and `HasWeakSheafify J AddCommGrpCat`; the rank-one theorem on a site also needs them on every slice site `J.over X`. The ringed-space theorem has no such hypotheses: Lean finds these instances for the site of opens.

## References

Tag 0B8M (on the ringed-space theorem); Tag 03EM (the internal hom).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B8M](https://stacks.math.columbia.edu/tag/0B8M) | `isInvertible_of_isFiniteLocallyFreeOfRank_one` | locally free of rank one implies invertible |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocallyTrivialInvertible/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
