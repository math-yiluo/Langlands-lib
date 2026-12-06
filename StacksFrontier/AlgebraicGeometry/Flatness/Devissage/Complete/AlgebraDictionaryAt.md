# Distinguished points in the affine dévissage dictionary

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.AlgebraDictionaryAt`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A one-step dévissage at a point `x` (`OneStepDevissageAt`, Stacks 05H5) has affine schemes and chosen points `z` of `Z` and `y` of `Y`. The file reads the conditions on these points as conditions on the corresponding primes of the rings of functions, in the form of Stacks 05HZ. A prime is passed together with an equation identifying it with the prime `(X.isoSpec.hom x).asIdeal` of a point.

## Main definitions and results

- `Ideal.ResidueField.congr`: the residue fields of two equal primes are isomorphic, compatibly with the structure maps (`Ideal.ResidueField.congr_algebraMap`).
- `comap_asIdeal_isoSpec_hom_eq_iff`: for `π : Z ⟶ Y` of affine schemes and a point `y` of `Y` with prime `qY`, a prime `p` of `Γ(Z, ⊤)` contracts to `qY` exactly when its point of `Z` maps to `y`. Consequences: `comap_asIdeal_isoSpec_hom`, the prime of a point contracts to the prime of its image; `eq_of_comap_asIdeal_isoSpec_hom_eq`, if the fibre of `π` over `y` is `{z}`, the prime of `z` is the only prime over `qY`.
- `Scheme.residueFieldIsoOfAffine`: for `X` affine, the residue field of `x` is that of its prime; `Scheme.algebraMap_residueFieldIsoOfAffine` and `Scheme.algebraMap_congr_residueFieldIsoOfAffine` say it carries the structure map to evaluation of global functions at `x`, and `Scheme.Γevaluation_residueFieldCongr` moves evaluation across equal points.
- `purelyTranscendental_residueField_appTop`: for `g : Y ⟶ S` of affine schemes, `g y = s`, and primes `r` and `p` of `s` and `y` with `r` the contraction of `p`, if `κ(y)` is purely transcendental over `κ(s)` then the residue field of `p` is purely transcendental over that of `r`. The extension is transported through the identifications of residue fields.
- In `OneStepDevissageAt`: `comap_upperPrime_appTop` and `upperPrime_unique` (the prime of `z` lies over the prime of `y` and is the only one; Stacks 05HZ (2)), `comap_lowerPrime_appTop` (the prime of `y` lies over the prime of `f x`) and `purelyTranscendental_residueField` (Stacks 05HZ (1)).

Names are in the namespace `AlgebraicGeometry` unless they begin with `Ideal`. The conditions of a pointed stage that involve the fibre module, its support and its dimension, are not treated in this file; nor is a whole chain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/AlgebraDictionaryAt.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
