# Higher cohomology of a quasi-coherent module vanishes on affine opens

Module `StacksFrontier.AlgebraicGeometry.Cohomology.Cech.AffineVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme `X`, a quasi-coherent `𝒪_X`-module `F`, an affine open `U` and `p > 0`, the cohomology group `Hᵖ(U, F)` is zero.

## Main result

- `isZero_hgroup_of_isAffineOpen`: for `F` quasi-coherent, `U` affine and `0 < p`, the object `Hgroup X.ringCatSheaf U p F` of `AddCommGrpCat` is zero.

All other declarations are private.

## Proof

The file applies a basis criterion from another file: cohomology vanishes on the members of a basis if the basis is closed under the relevant intersections, a chosen family of covers is cofinal, and Čech cohomology vanishes for those covers. Here:

- the basis is the affine opens of `X`;
- the covers are the standard covers of an affine open `V` by basic opens `X.basicOpen (g i)` of finitely many sections `g i` over `V` whose basic opens cover `Spec Γ(X, V)`; finite intersections of their members are basic opens of products, hence affine;
- they are cofinal: each point of `V` lies in a basic open of `V` inside a member of a given cover, and `V` is quasi-compact;
- positive-degree Čech cohomology of a quasi-coherent module for a standard cover vanishes, by a result of another file.

The standard covers are indexed by `Fin n`, while the criterion needs index types in the universe of the space, so the file transports Čech vanishing to the reindexing along `ULift`, working on cochains.

## Watch for

Cohomology is `Hgroup`, the library's own derived-functor model of sheaf cohomology on an open, not a Mathlib definition; vanishing is stated as `IsZero`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01XB](https://stacks.math.columbia.edu/tag/01XB) | `isZero_hgroup_of_isAffineOpen` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 1.3.1 | `isZero_hgroup_of_isAffineOpen` | more general |
| EGA | I 5.1.9.2 | `isZero_hgroup_of_isAffineOpen` | more general |
| EGA | II 5.2.4 | `isZero_hgroup_of_isAffineOpen` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/Cech/AffineVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
