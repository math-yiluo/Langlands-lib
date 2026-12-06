# Presentation of a direct summand of a free sheaf of modules

Module `StacksFrontier.Topology.Sheaves.RecoveryExtend.FiniteLocallyFreeRetract`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let J be a Grothendieck topology on a category C, R a sheaf of rings for J (valued in `RingCat`), with sheafification of presheaves of abelian groups and the identification of the morphisms it inverts with the locally bijective ones, everything in one universe u. Let F be a sheaf of R-modules that is a retract of the free module R^(I): morphisms i : F ⟶ R^(I) and r : R^(I) ⟶ F with r ∘ i = id_F.

`Stacks.SheafOfModules.presentationOfRetractFree i r hir` is a presentation of F (Mathlib's `F.Presentation`) with generators and relations both indexed by I: r is a cokernel of the endomorphism id − i ∘ r of R^(I), checked directly from r ∘ i = id. The instance `presentationOfRetractFree_isFinite` makes this presentation finite when I is finite, so a retract of a finite free module is of finite presentation.

The module docstring's main result, that on a ringed space with local stalks a direct summand of a finite locally free module is finite locally free (Tag 0BCI), is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/RecoveryExtend/FiniteLocallyFreeRetract.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 2 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
