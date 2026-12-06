# Coherence of cohomology of strictly perfect complexes

Module `StacksFrontier.AlgebraicGeometry.Perfect.PseudoCoherentComplex.Coherence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a locally Noetherian scheme `X`, `isCoherent_finiteFree` proves coherence of a finite free module sheaf, a finite coproduct of copies of the structure sheaf, which is coherent (Stacks Tag 01XZ). `isCoherent_of_isDirectSummandOfFiniteFree` gives the result for a direct summand of one: the split projection makes it of finite type and the split inclusion makes it a submodule of a coherent module (Stacks Tag 01BY). Coherence here is `Stacks.SheafOfModules.IsCoherent`; `SheafOfModules.IsCoherent.stacksIsCoherent` and `Stacks.SheafOfModules.IsCoherent.rootIsCoherent` translate between it and `_root_.SheafOfModules.IsCoherent`, which has the same fields, and `isCoherentStacks_of_iso` transports it along an isomorphism.

`CategoryTheory.ObjectProperty.prop_homology` gives that a complex with terms in a weak Serre subcategory has homology in the same subcategory, by closure under the operations defining homology. Since a strictly perfect complex has every term a direct summand of a finite free module and coherent modules form a weak Serre subcategory, `isCoherent_homology_of_isStrictlyPerfect` gives coherence in each degree.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/PseudoCoherentComplex/Coherence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
