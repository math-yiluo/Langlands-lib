# Generic points and restriction of birational maps

Module `StacksFrontier.AlgebraicGeometry.NormalizationBaseChangeBirational.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`mem_genericPoints_iff_forall_specializes_eq` characterizes a component generic point in a quasi-sober T₀ space as a point with no proper generalization (its forward half, `eq_of_specializes_of_mem_genericPoints`, needs no sobriety). This and the open-immersion topology give `mem_genericPoints_target_of_isOpenImmersion`. Isomorphisms biject generic points and induce stalk isomorphisms, giving `isBirational_of_iso`.

`isBirational_of_comp_of_isBirational` deduces birationality of `f` from birationality of `g` and of `f ≫ g`, provided the inverse image under `g : B ⟶ C` of the generic points of `C` is exactly the set of generic points of `B`. Cancel the bijection on generic points and the isomorphism on generic stalks. `IsBirational.restrict` proves that restricting a birational morphism to an open of its target remains birational: the relevant generic points are those lying in the two opens and the open immersions identify their stalks.

The module docstring also announces composition of birational morphisms, a cancellation lemma for generic-point-preserving composites and the reduction functor `X ↦ X_red`; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NormalizationBaseChangeBirational/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 9 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 4 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
