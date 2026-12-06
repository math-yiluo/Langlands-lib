# Quasi-coherence of direct images

Module `StacksFrontier.AlgebraicGeometry.Scheme.FunctorialityQuasiCoherent.Basic.Pushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The pushforward of a quasi-coherent module along a quasi-compact and quasi-separated morphism of schemes is quasi-coherent (Tag 01LC); this is the instance `pushforward_isQuasicoherent`.

The proof first extends affine basic-open localization. Let `M` be quasi-coherent on `X`, `g` a section of the structure sheaf over an open `W`, and `U ⊆ W` a quasi-compact open. By `exists_pow_smul_res_eq_zero_of_isCompact`, a section on `U` vanishing on `U ∩ D(g)` is killed by a power of `g` restricted to `U`. If `W` is quasi-separated, `exists_res_eq_pow_smul_of_isCompact` says that any section on `U ∩ D(g)` lifts to `U` after multiplication by a power of `g`. Both are proved by induction on finite unions of affine opens; in the lifting argument the first result kills differences on quasi-compact intersections, and the resulting sections glue. Taking `U = W` gives `isLocalizedModule_basicOpen_of_isCompact`: for `W` quasi-compact and quasi-separated, the restriction `Γ(M, W) → Γ(M, D(g))` is the localization at the powers of `g`, since `g` is invertible on `D(g)`.

For an affine open of the target of the morphism, its preimage is quasi-compact and quasi-separated, and preimages of basic opens are the basic opens of the pulled-back functions. The localization theorem therefore gives the affine criterion for the direct image to be the sheaf associated to its sections, hence quasi-coherence over each affine open; the affine opens cover the target.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01LC](https://stacks.math.columbia.edu/tag/01LC) | `pushforward_isQuasicoherent` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 1.4.1 | `isLocalizedModule_basicOpen_pushforward` | more general |
| EGA | III 1.4.10 | `pushforward_isQuasicoherent` | q = 0 |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/FunctorialityQuasiCoherent/Basic/Pushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
