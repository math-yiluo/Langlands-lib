# On a locally Noetherian scheme, quasi-coherent of finite type implies coherent

Module `StacksFrontier.AlgebraicGeometry.Cohomology.LocallyNoetherian.StructureSheafCoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A sheaf of modules is coherent when it is of finite type and, over every open, the kernel of every map to it from a finite free module is of finite type. On a locally Noetherian scheme, the second condition holds for any quasi-coherent module of finite type. In particular the structure sheaf is coherent.

## Main results

- `exists_finite_tilde_iso_kernel_free`: on `Spec R` with `R` Noetherian, for `I` finite and any `R`-module `N`, the kernel of any `φ : free I ⟶ N^~` is `M^~` for some finite `R`-module `M`.
- `isFiniteType_kernel_free`: on a locally Noetherian scheme `Y`, for `G` quasi-coherent of finite type and `I` finite, the kernel of any `free I ⟶ G` is of finite type.
- `isCoherent_of_isQuasicoherent_of_isFiniteType`: on a locally Noetherian scheme, a quasi-coherent module of finite type is coherent.
- `isCoherent_unit`: the structure sheaf of a locally Noetherian scheme is coherent.
- Helpers: restriction along an open immersion preserves finite limits, colimits and zero morphisms (`preservesFiniteLimits_restrictFunctor`, `preservesColimits_restrictFunctor`, `preservesZeroMorphisms_restrictFunctor`); `kernelFreeIso` transports the kernel of a map out of a free module along any functor of sheaves of modules preserving finite limits, coproducts of shape `I` and zero morphisms and identifying the structure sheaves.

## Proof

On an affine open `W`, the map restricted to `Spec Γ(Y, W)` comes from a map `R^I ⟶ N` because `~` is fully faithful; its kernel is a submodule of a finite free module over a Noetherian ring, hence finite. The kernel therefore satisfies the affine-local condition (4) at every affine open, and `isFiniteType_of_cover_isFiniteTildeOn`, from another file, turns (4) on an affine cover into finite type. For coherence, the kernel condition over an open `U` is moved along the equivalence between modules on the slice site over `U` and modules on the scheme `U`.

## Watch for

Coherence is the library's class `SheafOfModules.IsCoherent` (root namespace), not a Mathlib notion. The finiteness and quasi-coherence hypotheses of `isFiniteType_kernel_free` are explicit arguments. The proof does not use that kernels of maps of quasi-coherent modules are quasi-coherent.

## References

Tag 01XZ, Tag 01PB, Tag 00IK.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 4.3.2 | `preservesColimits_restrictFunctor` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/LocallyNoetherian/StructureSheafCoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
