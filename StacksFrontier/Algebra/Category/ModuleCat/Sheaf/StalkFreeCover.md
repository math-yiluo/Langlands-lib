# A finitely presented module sheaf with free stalk is free near the point

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkFreeCover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `(X, 𝒪_X)` be a ringed space and `M` a sheaf of `𝒪_X`-modules of finite presentation. If the stalk `M_x` is free of finite rank over the stalk of `𝒪_X` at `x`, then `M` is free of that rank on an open neighbourhood of `x`. The file proves this by unpacking finite presentation into explicit sections and matrices.

## Main results

- `Stacks.SheafOfModules.exists_iso_free_over_of_stalk_iso_free`: for `X : TopCat`, a sheaf of rings `R` on `X` (commutativity is not required in the statement), `M` satisfying Mathlib's `IsFinitePresentation`, and a linear equivalence `M_x ≃ₗ[R_x] (ULift (Fin r) →₀ R_x)`, there is an open `U ∋ x` with `M.over U ≅ free (ULift (Fin r))`.
- `nonempty_over_iso_free_of_stalk_basis`: the same from a finite `Module.Basis` of the stalk.
- `nonempty_localPresentation`: near every point, `M` has a `LocalPresentation`: finitely many generating sections over an open neighbourhood and a finite relation matrix, such that the generators generate, and the relations generate all relations, locally at every point.
- `exists_chart`: near `x`, sections `s` and matrices with `s = A·u`, `u = B·s` (`u` the generators), `A·B = 1` and `rel·B = 0`.
- `nonempty_over_iso_free_of_inj_of_surj`: sections over `U` trivialise `M.over U` if their combinations are injective over every open `V ≤ U` and surjective locally.
- `exists_kernel_section`: over any site, a section killed by `g` comes from `kernel g`.

Supporting material, mostly over an arbitrary site: coordinates on `free ι` for finite `ι` (`freeProj`, `freeCoord`, `freeMk`), restriction maps (`res`, `resR`), the morphism `freeToOver : free ι ⟶ M.over U` given by sections, coordinates with scalars in `R(V.left)` (`coordsOver`, `coords`), the matrix `freeMat`, and `germ`.

## Proof

Since the `s` are chosen with germs the given basis, `A·B = 1` and `rel·B = 0` hold on germs, hence on a neighbourhood. There a relation `c` among the `s` makes `c·A` locally a combination of the rows of `rel`, so `c = c·A·B = 0`: injectivity. Epimorphy comes from local surjectivity; mono and epi give an isomorphism.

## Watch for

- The main theorems are for ringed spaces only (the site `Opens X`), with `X`, `R` and `M` in one universe, and finite rank.
- Over an arbitrary site, the coordinates and `freeToOver` assume `HasWeakSheafify` and `WEqualsLocallyBijective` for abelian groups, on `J` or `J.over U`.
- `LocalPresentation` is the library's own notion; `nonempty_localPresentation` is described as the concrete content of Tag 01BN, obtained from Mathlib's `IsFinitePresentation`.
- The isomorphism is with `M.over U`, the restriction to the slice site over `U`.

## References

Tags 0B8J and 01BN; see also the tables below.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B8J](https://stacks.math.columbia.edu/tag/0B8J) | `exists_iso_free_over_of_stalk_iso_free` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.2.5 | `LocalPresentation` | local clause at a point |
| EGA | 0 5.2.7 | `exists_iso_free_over_of_stalk_iso_free` | free case G = O^r |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/StalkFreeCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 126 declarations of the source file 118 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.coordsOver_add`, `Stacks.SheafOfModules.coordsOver_bijective`, `Stacks.SheafOfModules.coordsOver_map`, `Stacks.SheafOfModules.coordsOver_ofCoordsOver`, `Stacks.SheafOfModules.overSection_val`, `Stacks.SheafOfModules.subsingleton_over_hom`, `Stacks.SheafOfModules.subsingleton_over_op_hom`, `Stacks.SheafOfModules.sum_mul_sum_mul'`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
