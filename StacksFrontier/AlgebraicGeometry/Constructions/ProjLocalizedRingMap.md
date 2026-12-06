# Ring restriction maps for standard opens of Proj

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjLocalizedRingMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `S` be a nonnegatively graded commutative ring, and `f ∈ S_d`, `g ∈ S_e` with `d, e > 0` and `D₊(g) ⊆ D₊(f)`. `localizedRingMap` gives the `S`-algebra map `S_f → S_g`. The containment provides `gʳ = af` with homogeneous `a`, so `f` is a unit in `S_g`, and the universal property defines the map. `degreeZeroRingMap` gives `S₍f₎ → S₍g₎` over `S₀` using the homogeneous factorization (through `degreeZeroMapOfFactorization`, built from Mathlib's `awayMapₐ` and the file's `HomogeneousLocalization.mapIdₐ`, which is Mathlib's `mapId` as an `S₀`-algebra map), and `val_degreeZeroRingMap` identifies it with the restriction of the ordinary localization map.

`isLocalizationAway_degreeZeroRingMap` exhibits `S₍g₎` as `S₍f₎` localized at `g^d/f^e`. The image of this fraction has inverse `f^e/g^d`; a homogeneous degree-zero `a/gⁿ` is the image of `a·g^((d−1)n)/f^(en)` divided by the `n`-th power of `g^d/f^e`. Equality after localization is checked by clearing a power of `g`. The maps need only existence of positive degrees, whereas the element inverted uses the specified degrees. The ordinary map needs additive submonoid pieces, while the degree-zero map uses additive subgroup pieces.

References: Tag 01M4.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjLocalizedRingMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
