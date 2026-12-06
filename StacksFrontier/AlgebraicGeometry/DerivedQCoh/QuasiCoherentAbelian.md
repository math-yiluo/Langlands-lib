# The abelian category of quasi-coherent modules on an affine scheme

Module `StacksFrontier.AlgebraicGeometry.DerivedQCoh.QuasiCoherentAbelian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R`, the file shows that the quasi-coherent `𝒪_{Spec R}`-modules form an abelian full subcategory of all `𝒪_{Spec R}`-modules (as `SheafOfModules` over `(Spec R).ringCatSheaf`).

- `Stacks.DerivedQCoh.isQuasicoherent_prod`: a binary product of quasi-coherent modules on `Spec R` is quasi-coherent. Both factors are tildes of `R`-modules, and the tilde functor preserves finite limits.
- Instances: the quasi-coherent modules contain a zero object (`0^~`), and are closed under cokernels (from `Scheme.Modules.stacks_isQuasicoherent_cokernel`), binary products and finite products.
- `Stacks.DerivedQCoh.abelianQuasiCoherent` (instance, Stacks 01IC): the full subcategory is abelian, by Mathlib's criterion for full subcategories; closure under kernels comes from an imported file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01IC](https://stacks.math.columbia.edu/tag/01IC) | `abelianQuasiCoherent` | abelian category |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedQCoh/QuasiCoherentAbelian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
