# Pasting and Mayer–Vietoris for derived base change

Module `StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.Derived.MayerVietoris`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In `Stacks.AlgebraicGeometry.FlatBaseChangeDerived`, `isIso_schemeBaseChange_comp_iff` concerns two vertically stacked commutative squares with flat horizontal maps g, g′, h and flat upper vertical maps j, j′. For a bounded-below complex K of injectives on the upper-right scheme, if the upper-square map is invertible at K, then the outer map is invertible at K exactly when the lower-square map is invertible at j_*K. Flat pullback is computed on the complex and direct image along the flat upper maps preserves injectives. The factorization of the underived comparison lifts to this test in the bounded-below derived category.

For a commutative square with flat horizontal maps and a source cover X = U ∪ V, `isIso_schemeBaseChange_of_cover` tests the derived base-change map at an 𝒪_X-module F in degree zero. For each W = U, V, U ∩ V, both the base-change map for W ↪ X and that for the composite W → X → S must be invertible at F|_W. Restricting a bounded-below injective resolution to W and pushing it back gives the objects of the Mayer–Vietoris comparison; the pasting criterion shows invertibility there, and the restriction-cover triangle gives invertibility at F. This does not establish the local hypotheses.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/Derived/MayerVietoris.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
