# Quasi-coherence of internal Hom with finitely presented source

Module `StacksFrontier.AlgebraicGeometry.InternalHomCoherent.Quasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`sheafHom_isQuasicoherent`: on a scheme X, if F is of finite presentation and G is quasi-coherent, the internal Hom `sheafInternalHom (spaceRingedSite X.sheaf) F G` from F to G is quasi-coherent. It follows from the local kernel description of the internal Hom (Tag 01CQ, first clause) and `isQuasicoherent_of_locally_isoKernel`: a module which around each point is isomorphic, on the slice site over an open U, to the kernel of a map between finite coproducts of copies of G restricted to U, is quasi-coherent. Passing from the slice-site description to the open subscheme along the equivalence `Scheme.Modules.overEquiv` preserves that kernel and the coproducts (`isQuasicoherent_overEquiv_finCoprod`, `isQuasicoherent_overEquiv_kernel`); quasi-coherent modules are closed under finite coproducts (`isQuasicoherent_finCoprod`) and kernels, and quasi-coherence is local.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AXZ](https://stacks.math.columbia.edu/tag/0AXZ) | `sheafHom_isQuasicoherent` | quasi-coherence |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/InternalHomCoherent/Quasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.isQuasicoherent_of_iso` is `AlgebraicGeometry.stacks_isQuasicoherent_of_iso` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
