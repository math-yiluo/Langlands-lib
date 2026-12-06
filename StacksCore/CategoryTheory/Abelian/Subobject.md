# Subobject correspondence in an abelian category

Module `StacksCore.CategoryTheory.Abelian.Subobject`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main results

For a morphism `f : X ⟶ Y` in an abelian category, `Abelian.Subobject.imageSubobject_eq_kernelSubobject` identifies its image subobject with the kernel of its cokernel projection. For a subobject `V ⊆ Y`, `Abelian.Subobject.pullback_eq_kernelSubobject` identifies `f⁻¹(V)` with the kernel of `X → Y → Y/V`. The first identity uses the image–kernel comparison; the second pulls back the kernel presenting `V`.

For arbitrary `f`, `Abelian.Subobject.pullback_exists_eq_sup` and `Abelian.Subobject.exists_pullback_eq_inf` give
`f⁻¹(f(U)) = U ⊔ ker f` and `f(f⁻¹(V)) = V ⊓ im f`. Factorization through the image reduces these identities to the epic and monic cases. For epic `f`, `MonoOver.fullyFaithfulPullbackOfEpi` proves full faithfulness of pullback on monomorphisms over the target: the counit of the image–pullback adjunction is an isomorphism.

For epic `f`, `Abelian.Subobject.epiOrderIso` identifies `Subobject Y` with the subobjects of `X` containing `ker f`, via pullback and direct image. In particular `Abelian.Subobject.cokernelOrderIso` identifies subobjects of the quotient by `U` with the interval above `U`. The instance `CategoryTheory.instIsModularLatticeSubobject_stacksCore` proves modularity of the subobject lattice, transporting the modular identity for `U ≤ W` to the quotient by `U` and using the interaction of direct image with joins and pullbacks.

## Watch for

The order equivalence for `f` assumes epicness; the two image–preimage formulas do not. The module docstring also describes covering pairs `A ⋖ B` with simple quotient `B/A`, and the transport of subquotients along epimorphisms and monomorphisms; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/CategoryTheory/Abelian/Subobject.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 13 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
