# Right derived values of functors that already invert the system

Module `StacksFrontier.CategoryTheory.Functor.Derived.DerivableOfInverts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F : D ⥤ D′ invert a class W of arrows of D. The cocone `valueCoconeOfInverts F W hW X` on the diagram of W-arrows out of X has vertex F(X), and its leg at s : X → X′ is the inverse of F(s). If W contains identities, `isRightDerivedValueAt_valueCoconeOfInverts` shows that this cocone is a right derived value at X: the identity index with the identity retraction supplies the essential-constancy witness. Hence `isRightDerivable_of_isInvertedBy`: F is right derivable along W. By `IsRightDerivedValueAt.isoObjOfInverts`, any other right-value cocone at X has vertex isomorphic to F(X), both being colimits.

The module docstring also announces the dual statements for left derived values, the invertibility of every leg of a right value, and results on a factorisation through a localization; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Functor/Derived/DerivableOfInverts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 5 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
