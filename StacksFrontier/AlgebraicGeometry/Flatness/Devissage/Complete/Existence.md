# Existence of complete dévissage after elementary étale localization

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.Existence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Stacks 05HR: a quasi-coherent module of finite type acquires a complete dévissage at any point after elementary étale neighbourhoods.

- `HasEtaleNeighborhoodCompleteDevissageAt f F x` (definition): there are elementary étale neighbourhoods `U` of `x` and `V` of `f x` and a morphism `h : U ⟶ V`, locally of finite type, commuting with the structure maps and matching the distinguished points, such that the pullback of `F` to `U` has a complete dévissage along `h` at the point of `U`.
- `hasEtaleNeighborhoodCompleteDevissageAt`: this holds for every `f : X ⟶ S` locally of finite type, every quasi-coherent `F` of finite type and every `x : X`. The dévissage may be empty: when `x` is not in the support of `F`, the empty one on the complement of the support serves.
- `fiberSupportDim f F x`: the Krull dimension, in `WithBot ℕ∞`, of the support of `F` on the whole fibre through `x` (not the local dimension at `x`); `fiberSupportDim_eq` reads it on the fibre over any point equal to `f x`.
- `fiberSupportDim_le_of_etaleSquare`: when the pullback of `F` to an étale neighbourhood has a one-step dévissage at the new point, its fibre-support dimension is at most that of `F` at `x`. It rests on `topologicalKrullDimAt_fiberSupport_eq_of_etaleSquare`, étale invariance of the local dimension of the fibre support (Stacks 04N4).
- `isQuasicoherent_isFiniteType_cokernel`: the cokernel of a map from a finite free module into the direct image of the module of a one-step dévissage is quasi-coherent of finite type.
- `IsGenericPoint.map_eq_of_isOpenMap`: a continuous open map into an irreducible T0 space sends the generic point to the generic point.

The proof is a well-founded induction on `fiberSupportDim`. At a point of the support, Stacks 05H6 gives a one-step dévissage after elementary étale neighbourhoods, and Stacks 05HF a map `α` from a finite free module, invertible over the generic point of the distinguished fibre, whose cokernel has smaller fibre-support dimension. The induction hypothesis applies to that cokernel; Stacks 05HE transports the one-step dévissage through the neighbourhoods so obtained, Stacks 05HK carries the dévissage of the cokernel to their fibre product, and `exists_etaleNeighborhood_completeDevissageAt_of_cokernelDevissage` joins the two.

The module docstring also describes Stacks 05HU, the version over a whole fibre; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05HR](https://stacks.math.columbia.edu/tag/05HR) | `hasEtaleNeighborhoodCompleteDevissageAt` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/Existence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 51 declarations of the source file 15 are kept. The 36 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
