# Coherence and support tools for finite sums of modules

Module `StacksFrontier.AlgebraicGeometry.IrreducibleDevissage.Coproduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The modules on a scheme form an abelian category, so they have finite products and, by `hasFiniteBiproducts_modules`, finite biproducts; this is not an instance in Mathlib. For a module N on X and a finite type J, `isZero_biproduct_const_of_isEmpty` says that the biproduct ⨁_J N is zero when J is empty, and `shortExact_biproduct_ι` gives the short exact sequence from N, included as the factor j, to ⨁_J N and on to the cokernel of that inclusion. That cokernel is the biproduct over the other indices, so induction on the cardinality of J gives `isCoherent_biproduct_const`: a finite biproduct of copies of a coherent module is coherent.

For a morphism i : W ⟶ X and a module M on W, `pushforwardCoproductConstIso` identifies the direct image of the coproduct ∐_{Fin r} M with the biproduct of r copies of the direct image of M: the direct image is an additive functor and so preserves finite biproducts, with no hypothesis on i. Hence `isCoherent_pushforward_coproduct_const`: if the direct image of M is coherent, so is that of ∐_{Fin r} M.

`supp_subset_of_epi` shows that for an epimorphism B ⟶ C of modules on X, `supp C ⊆ supp B`: an epimorphism is surjective on stalks, so a nonzero element of a stalk of C lifts to a nonzero element of the stalk of B.

The filtration of a finite biproduct by its factors, the reduction of step 4 of the proof of Tag 01YF to a single short exact sequence, and the other results announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/IrreducibleDevissage/Coproduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 8 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
