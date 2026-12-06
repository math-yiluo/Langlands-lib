# Making a quasi-finite morphism finite after an elementary étale base change

Module `StacksFrontier.AlgebraicGeometry.Flatness.FiniteNeighborhood`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` be locally of finite type and `x` a point of `X` isolated in its fibre. The file shows that after base change along a suitable elementary étale neighbourhood `(U, u)` of `(S, f x)`, an open subscheme of `X ×_S U` is finite over `U`, has exactly one point over `u`, and that point maps to `x` with the same residue field. These properties persist under further elementary étale neighbourhoods.

## Definitions

- `IsFiniteNeighborhoodAt f x U V`: for an étale neighbourhood `U` of `f x` and an open `V` of `X ×_S U`, the map `V ⟶ U` is finite, exactly one point of `V` lies over the distinguished point `u`, and every such point maps to `x` and induces an isomorphism of residue fields.
- `FiniteNeighborhoodAt f x`: an elementary étale neighbourhood of `f x` with an open `V` satisfying `IsFiniteNeighborhoodAt`.
- `fiberAfterElementaryEtaleIso`: for an elementary neighbourhood `U` of `s`, the fibre of `X ×_S U ⟶ U` over `u` is isomorphic to the fibre of `f` over `s`, compatibly with the maps to `X`.

## Results

- `exists_etaleNeighborhood_finiteAt` (Tag 02LK, existence; EGA IV 18.12.1): if `f` is locally of finite type and `f.asFiber x` is an isolated point of its fibre, then a `FiniteNeighborhoodAt f x` exists.
- `isFiniteNeighborhoodAt_baseChange` (Tag 02LK, elementary étale refinement): if `V` works for `U`, then for any elementary étale neighbourhood `U'` of `u`, the preimage of `V` in `X ×_S U'` works for the composite neighbourhood.
- `pullback_fst_residueFieldMap_isIso_of_elementary`: over an elementary neighbourhood, the projection to `X` is an isomorphism on residue fields at every point over `u`.

Helper lemmas: uniqueness of the point over `u` survives elementary base change, and a ring map bijective on residue fields at a prime gives an isomorphism of residue fields on spectra.

## Proofs

For existence, isolatedness gives quasi-finiteness at `x`. One passes to affine opens around `f x` and `x` and applies the algebraic statement `Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq`, which gives an étale algebra `R` over the base ring and an idempotent `e` of the tensor product. The neighbourhood is `Spec R` and `V` is the image of the basic open of `e`. Refinement uses that finiteness is stable under base change, together with the helper lemmas.

## To watch for

- `V` is only asserted to be open in `X ×_S U`; nothing is said about its complement.
- All schemes, including the neighbourhood, lie in one universe.
- The definition choosing such data at an isolated point, which the module docstring announces, is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02LK](https://stacks.math.columbia.edu/tag/02LK) | `exists_etaleNeighborhood_finiteAt` | existence |
| [02LK](https://stacks.math.columbia.edu/tag/02LK) | `isFiniteNeighborhoodAt_baseChange` | elementary étale refinement |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 18.12.1 | `exists_etaleNeighborhood_finiteAt` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/FiniteNeighborhood.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 22 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Flatness.finiteNeighborhoodAt`, `Stacks.Flatness.isIsolatedPoint_cast_asFiber`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
