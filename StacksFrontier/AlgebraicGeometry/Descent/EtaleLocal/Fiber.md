# Fibres of étale morphisms

Module `StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Fiber`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file studies residue fields and fibres of étale morphisms of schemes, and shows that in a commutative square with étale vertical arrows the induced morphism between fibres is étale.

## Main definitions and results

- `LocallyQuasiFinite.stacks_of_etale` (instance): an étale morphism is locally quasi-finite.
- `finite_residueField_of_etale_fibers` and `isSeparable_residueField_of_etale_fibers`: if `f : X ⟶ S` is such that, for every point s of S, the fibre of f over s is étale over `Spec κ(s)`, then for every point x of X the residue field κ(x) is finite and separable over κ(f x).
- `etale_residueFieldMap`: for f étale, `Spec κ(x) ⟶ Spec κ(f x)` is étale.
- `fiberMap`: given a commutative square `g' ≫ f = f' ≫ g` with `f' : U' ⟶ V'`, `f : U ⟶ V`, `g' : U' ⟶ U`, `g : V' ⟶ V`, and a point v' of V', the canonical morphism from the fibre of f' over v' to the fibre of f over g v'.
- `etale_fiberMap`: if g' and g are étale, `fiberMap` is étale.

## Proofs

On affine opens the ring map is étale; at each prime of the base ring, `Algebra.FormallyUnramified.finite_of_free` gives finiteness of the fibre over the residue field, hence quasi-finiteness. For the residue fields, the fibre over f x is locally Artinian, so `Spec κ(x)` is a closed subscheme of it; this makes κ(x) finite type and formally unramified over κ(f x), hence finite and separable. `fiberMap` is written as a composite of base changes of étale morphisms.

## Watch for

The hypothesis that the fibres are disjoint unions of spectra of finite separable extensions is expressed as étaleness of each fibre over the spectrum of the residue field. Finiteness and separability refer to the algebra structure given by the residue field map.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [04NI](https://stacks.math.columbia.edu/tag/04NI) | `etale_fiberMap` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 17.4.3 | `LocallyQuasiFinite.stacks_of_etale` | étale morphisms |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/EtaleLocal/Fiber.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.LocallyQuasiFinite.of_etale` is `AlgebraicGeometry.LocallyQuasiFinite.stacks_of_etale` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
