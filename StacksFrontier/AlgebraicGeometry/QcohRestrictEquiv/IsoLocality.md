# Detecting isomorphisms of module sheaves locally

Module `StacksFrontier.AlgebraicGeometry.QcohRestrictEquiv.IsoLocality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A morphism of sheaves of modules over a sheaf of rings on a site is an isomorphism exactly when its maps on sections at every object are isomorphisms (`isIso_val_app`, `isIso_of_isIso_val_app`). The proof passes through the underlying sheaves of abelian groups and uses reflection of isomorphisms.

`isIso_of_coversTop` localizes the test: for a family covering the top of the site, it suffices to test at objects mapping to some member of the family. `isIso_of_isIso_over` gives the slice-site version, assuming the restrictions `φ.over (X i)` are isomorphisms; it goes through `isIso_val_app_of_isIso_pushforward`. The converse reading of `φ.over` that the module docstring lists is not in the file.

For sheaves of modules over any sheaf of rings on a scheme, `isIso_of_isIso_restrictOver` proves that invertibility on an open cover implies invertibility of the original map. It compares sections on the smaller site to sections on the corresponding opens of the original scheme. No quasi-coherence condition is needed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QcohRestrictEquiv/IsoLocality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 10 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.QcohRestrictEquiv.isIso_over_of_isIso_val_app`, `Stacks.AlgebraicGeometry.QcohRestrictEquiv.isIso_val_app_of_iso_obj`, `Stacks.AlgebraicGeometry.QcohRestrictEquiv.isIso_val_app_pushforward_map`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
