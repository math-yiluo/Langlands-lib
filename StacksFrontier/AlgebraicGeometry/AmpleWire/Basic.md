# Tensor powers and ampleness of the structure sheaf

Module `StacksFrontier.AlgebraicGeometry.AmpleWire.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a monoidal category, `natTensorPowIsoUnit` identifies every natural tensor power of an object `L ≅ 𝟙` with `𝟙`, by induction with whiskering and the left unitor. `intTensorPowIsoUnit` does the same for the integer family `intTensorPow L L'`, whose negative powers are powers of `L'`, when both `L` and `L'` are isomorphic to the unit. `isEquivalence_tensorLeft_of_iso_unit` shows that tensoring on the left with such an `L` is an equivalence.

For sheaves of modules over a sheaf of commutative rings on a site, `isInvertible_of_iso_unit` deduces that a module isomorphic to the structure sheaf is invertible; in particular the structure sheaf is (`isInvertible_unit`). Its chosen tensor inverse is then isomorphic to the unit (`tensorInvIsoUnit`), and so is every integer power (`tensorPowIsoUnit`).

On a scheme `X`, `IsInvertibleModule X L` is this invertibility for `𝒪_X`-modules, and `tensorPowModule X L n` is the `n`-th integer tensor power, with isomorphisms in degrees `0` and `1`, the law `L^⊗n ⊗ L^⊗m ≅ L^⊗(n + m)` (`tensorPowModuleAddIso`) and invertibility of every power. `IsAmple X L` is `IsAmpleForPowers X (tensorPowModule X L)`; it implies that `X` is quasi-compact. `unitTensorPowIso` identifies every power of `𝒪_X` with `𝒪_X`, and `unitTensorPowBasis` transports along it the nowhere-vanishing basis `1`. With this basis the library's conditional criterion gives `isQuasiAffine_iff_isAmple`: a scheme is quasi-affine if and only if `𝒪_X` is ample. Its forward half and the affine case are `isAmple_unitModule_of_isQuasiAffine` and `isAmple_unitModule_of_isAffine`.

The module docstring also announces the independence of `IsAmple` from the chosen construction of the powers and the form of ampleness with the open set bundled; neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01QE](https://stacks.math.columbia.edu/tag/01QE) | `isQuasiAffine_iff_isAmple` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 5.1.2 | `isQuasiAffine_iff_isAmple` | more general |
| EGA | II 6.6.13 | `isQuasiAffine_iff_isAmple` |  |
| SGA | 6 II 2.2.10 | `isAmple_unitModule_of_isAffine` | Clause a) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleWire/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 23 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Ample.IsAmple.exists_affine_nonvanishingLocus`, `Stacks.Ample.isAmple_iff_isAmpleForPowers`, `Stacks.Ample.isAmple_iff_isOpen`, `Stacks.Ample.isQuasiAffine_of_isAmple_unitModule`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
