# An ample twist on a quasi-compact common-degree open of Proj

Module `StacksFrontier.AlgebraicGeometry.Properties.AmpleProjOpenImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `Y ⊆ Proj S` have a finite cover by standard opens of one positive degree `d` (a `CommonDegreeCover`), with `S` an ℕ-graded commutative ring. `isInvertibleModule_restrictedTwist` proves invertibility of `𝒪(dn)|_Y` for every integer `n`. `isIso_pullback_twistMultiplicationMap` gives the multiplication isomorphisms for pairs of such twists by the goodness criterion and the comparison between restriction and pullback. `isInvertibleModule_of_iso` shows that invertibility (`IsInvertibleModule`) is invariant under isomorphism.

With the degree-`d` invertibility instance and `Y` quasi-compact, `isAmple_restrictedTwist` proves `𝒪(d)|_Y` ample. The multiplication isomorphisms identify its positive tensor powers with `𝒪(nd)|_Y` by induction. The affine nonvanishing opens of sections of the latter twists yield the required affine neighborhoods of points after transport along those isomorphisms. The common-degree cover is a hypothesis here; the module docstring announces Tag 01Q2 for an arbitrary open immersion of a quasi-compact scheme into `Proj S`, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/AmpleProjOpenImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 6 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjAmpleTwist.exists_isAmple_pullback_twistingSheaf`, `Stacks.AlgebraicGeometry.ProjAmpleTwist.opensRangeTwistIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
