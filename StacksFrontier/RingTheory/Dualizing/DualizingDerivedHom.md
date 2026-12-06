# Derived Hom into a dualizing complex and its canonical maps

Module `StacksFrontier.RingTheory.Dualizing.DualizingDerivedHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a commutative ring and `ω` an object of the derived category of `ModuleCat.{max u v} A`, with derived Hom given by the fixed adjunction `StacksDraft.DerivedHom.derivedHomAdjunctionOverRing A`.

- `Dualizing.dualizingDerivedHomFunctor A ω`: the contravariant functor `K ↦ RHom_A(K, ω)`.
- `Dualizing.extIntoOmegaAt A ω i`: the functor `M ↦ Ext^i_A(M, ω)` on modules, morphisms from `M` in degree zero to `ω[i]`.
- `Dualizing.dualizingDerivedHom_finiteCohomology`: if `A` is Noetherian, `ω` is a dualizing complex and `K` has finitely generated cohomology, so has `RHom_A(K, ω)`. It is Tag 0G4H, whose hypotheses on the second argument (finite cohomology and finite injective dimension) a dualizing complex satisfies.

For an abstract derived tensor–Hom adjunction `d` with a chosen unit `one` and left unitor `lam`:

- `Dualizing.derivedHomothety`: the map `one ⟶ RHom(ω, ω)` transposed from the unitor at `ω`; `tensorMap_derivedHomothety_comp_evaluation` says that evaluating it returns the unitor.
- `Dualizing.bidualityMor`: the biduality map `K ⟶ RHom(RHom(K, ω), ω)`, transposed from evaluation after swapping the tensor factors; `dualizingBidualityMor` is it at the fixed adjunction over `A`.
- `Dualizing.bidualityMor_eq_internalCurryMor`: if the unitor is natural and satisfies the unitor–associator triangle, the biduality map is the inverse unitor, followed by tensoring with the derived homothety, followed by the internalized evaluation map of Tag 0A67.

The module docstring also announces the exchange of cohomological bounds, the preservation of boundedness, the transport of the derived homothety, and a criterion for biduality to be an isomorphism; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A7C](https://stacks.math.columbia.edu/tag/0A7C) | `dualizingDerivedHomFunctor` | the functor |
| [0A7C](https://stacks.math.columbia.edu/tag/0A7C) | `dualizingDerivedHom_finiteCohomology` | preservation of coherent objects |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DualizingDerivedHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 11 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
