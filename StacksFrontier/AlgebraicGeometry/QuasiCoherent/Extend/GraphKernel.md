# Extending a morphism by its graph kernel

Module `StacksFrontier.AlgebraicGeometry.QuasiCoherent.Extend.GraphKernel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `j : U ⟶ X` be a morphism of schemes, `F` a module on `X`, `G` a module on `U` and `φ : G ⟶ j^*F`. `graphKernelMap` is the map `F ⊞ j_*G ⟶ j_*j^*F`, `(a, b) ↦ η(a) − (j_*φ)(b)`, with `η` the unit of `j^* ⊣ j_*`; `graphKernel` is its kernel and `graphKernelProjection` its projection to `F`.

For `j` an open immersion, pullback along `j` preserves finite limits and biproducts, and the counit identifies `j^*j_*` with the identity, so the pulled-back map becomes `(a, b) ↦ a − φ(b)`. The categorical lemma `kernelBiprodDescIdNegIso` identifies the kernel of such a map with `G` via the graph. This gives `graphKernelPullbackIso : j^*(graphKernel) ≅ G`, and `graphKernelPullbackIso_hom_comp`: under it, `j^*` of the projection is `φ`. If `φ` is a monomorphism, so is the projection (`graphKernelProjection_mono`), since `j_*φ` is mono and the two components of a section determine each other (`graphKernel_ι_comp_fst_unit`).

`graphKernel_isQuasicoherent`: if moreover `j` is quasi-compact and `F`, `G` are quasi-coherent, the graph kernel is quasi-coherent, by closure under pullback, pushforward along a quasi-compact open immersion, biproducts (`stacks_isQuasicoherent_biprod`) and kernels. This is the construction behind the extension statements of Tag 01PE that carry a morphism.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiCoherent/Extend/GraphKernel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 23 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction_counit_isIso`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_biprod` is `AlgebraicGeometry.Scheme.Modules.stacks_isQuasicoherent_biprod` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
