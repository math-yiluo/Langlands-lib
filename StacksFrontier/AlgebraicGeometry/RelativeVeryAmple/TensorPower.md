# Tensor-power comparisons and ampleness

Module `StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For invertible scheme modules, `tensorPowModuleIsoOfIso` transports nonnegative powers along an isomorphism, and `tensorPowModulePowIso` identifies `(L^(⊗d))^(⊗n)` with `L^(⊗dn)` for integer d and `n ≥ 0`. The comparison `pullbackTensorPowModuleIso` commutes pullback with nonnegative powers. Each construction uses the unit at zero and the tensor comparison at a successor. They are built from `tensorModules` (the tensor product of 𝒪_X-modules), its functoriality `tensorModulesMapIso`, the pullback comparison `pullbackTensorModulesIso` (f^*(A ⊗ B) ≅ f^*A ⊗ f^*B, Tag 01CD) and the reindexing `tensorPowModuleCongr`. Separately, `stacksIsInvertible` converts the invertibility class, and `isEquivalence_tensorRightFunctor_of_isInvertibleModule` says that tensoring on the right by an invertible module is an equivalence.

The lemmas `isAmple_congr` and `isRelativelyAmple_congr` transport ampleness through module isomorphisms by comparing their powers, using `isAmpleForPowers_congr_nat`: ampleness of a family of powers only depends on its nonnegative degrees. If `d` is a positive natural number and `L^(⊗d)` is ample, `isAmple_of_isAmple_tensorPowModule` proves L ample: a nonvanishing open from exponent `n > 0` for the ample power comes from exponent `dn > 0` for L. The theorem `isRelativelyAmple_of_isRelativelyAmple_tensorPowModule` applies this on inverse images of affine opens of the base. This file proves the direction from a positive power to L.

The module docstring also announces a comparison of the two constructions of integer tensor powers, a quasi-affineness criterion for a module isomorphic to 𝒪_X, and a variant of the relative descent with the power given existentially; these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.6.9 | `isRelativelyAmple_of_isRelativelyAmple_tensorPowModule` | Clause (i) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeVeryAmple/TensorPower.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 15 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.RelativeVeryAmple.cardTensorPowerIso`, `Stacks.RelativeVeryAmple.isQuasiAffine_iff_isAmple_of_iso_unitModule`, `Stacks.RelativeVeryAmple.isRelativelyAmple_of_exists_isRelativelyAmple_tensorPowModule`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
