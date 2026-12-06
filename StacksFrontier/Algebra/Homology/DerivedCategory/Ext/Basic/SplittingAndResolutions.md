# Splitting a bounded derived object into its cohomology

Module `StacksFrontier.Algebra.Homology.DerivedCategory.Ext.Basic.SplittingAndResolutions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let C be an abelian category with a derived category and `HasExt`. For K in D(C) with cohomology concentrated in [a,b], assume that Extᵖ(Hⁱ(K),Hʲ(K)) vanishes for every i>j and every natural p≥2. Then `DerivedCategory.nonempty_iso_biproduct_singleFunctor_obj_homology_of_forall_ext_eq_zero` gives an isomorphism from K to the finite biproduct of Hⁱ(K)[−i] over a≤i≤b. It asserts existence, not a canonical splitting.

The proof proceeds by induction on the interval length. The top truncation triangle connects Hᵇ(K)[−b] to the shift of the lower truncation. The vanishing hypothesis implies this connecting map is zero: the relevant shifted maps from top cohomology to lower cohomology correspond to Ext in degrees b−j+1≥2, and a truncation argument passes from vanishing against the individual degrees to vanishing against the bounded lower truncation. Thus the triangle splits, and induction handles the lower summand.

The Ext hypothesis uses Mathlib's `Abelian.Ext`. The module docstring also announces resolution formulas and a general Ext²-vanishing corollary; those results are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0GM4](https://stacks.math.columbia.edu/tag/0GM4) | `nonempty_iso_biproduct_singleFunctor_obj_homology_of_forall_ext_eq_zero` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/Ext/Basic/SplittingAndResolutions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 44 declarations of the source file 20 are kept. The 24 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
