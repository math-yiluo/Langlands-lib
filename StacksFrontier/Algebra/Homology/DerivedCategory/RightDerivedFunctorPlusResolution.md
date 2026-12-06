# Injective objects are right acyclic

Module `StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive functor T : A → B between abelian categories with chosen derived categories, suppose A has enough injectives and the bounded below homotopy functor followed by target localization has a right derived functor. `stacks_rightAcyclic_of_injective` shows that any injective X of A is right acyclic for T. The complex with X in degree zero and zero elsewhere is termwise injective, so the derived unit there is invertible. Uniqueness compares this unit with the one defining right acyclicity. The more general resolution statements of the module docstring are not asserted here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorPlusResolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 34 declarations of the source file 2 are kept. The 32 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Functor.rightAcyclic_of_injective` is `CategoryTheory.Functor.stacks_rightAcyclic_of_injective` here.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
